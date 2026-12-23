/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Transfer.Outer

/-!
# Whole terminal transfer over a field of letters

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The whole terminal transfer»
(`sec:periodic-exchange`, `sc:middle-transfer`, `sc:whole-terminal-transfer`).

For letters in a field in which the proper matrices of `A` and `B` are nonsingular:

* `schur_eq_of_transfer`: equal middle determinants and equal transfers give `s_A = s_B`;
* `transfer_of_schur_eq_free`: if `s_A = s_B` persists when the top letter `h_M` is replaced by
  an arbitrary value, then the middle determinants and the transfers agree.  The top letter
  occurs only at the corner `(M, 0)` of the complete matrix, so no other entry changes.

The generic-letter form `schur_eq_iff_transfer` instantiates `h_M` as an independent letter.
Sorry-free.
-/

namespace SkewCoframeRigidity.Transfer

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Matrix

variable {L : Type*} {n : ℕ}

section Update

variable [Zero L] (h : ℕ → L) (t : L) (M : ℕ)

theorem letterOf_update {k : ℤ} (hk : k < M) :
    letterOf (Function.update h M t) k = letterOf h k := by
  unfold letterOf
  split_ifs with h1
  · rfl
  · rw [Function.update_of_ne]
    omega

variable {D : BetaDiagram (n + 1)}

theorem row_succ_lt_span (hD : D.Normalized) (i : Fin n) : D.row i.succ < (span D : ℤ) := by
  rw [← row_zero_eq_span hD]
  exact D.row_strictAnti (Fin.succ_pos i)

theorem col_castSucc_pos (hD : D.Normalized) (j : Fin n) : 0 < D.col j.castSucc := by
  have := D.col_strictAnti (show j.castSucc < Fin.last n from Fin.castSucc_lt_last j)
  rw [col_last_eq_zero hD] at this
  exact this

theorem properMatrixOf_update (hD : D.Normalized) (hM : span D = M) :
    properMatrixOf (Function.update h M t) D = properMatrixOf h D := by
  ext i j
  simp only [properMatrixOf, Matrix.of_apply]
  have := row_succ_lt_span hD i
  have := col_castSucc_pos hD j
  exact letterOf_update h t M (by omega)

theorem topVecOf_update (hD : D.Normalized) (hM : span D = M) :
    topVecOf (Function.update h M t) D = topVecOf h D := by
  ext i
  simp only [topVecOf]
  have := row_succ_lt_span hD i
  rw [col_last_eq_zero hD]
  exact letterOf_update h t M (by omega)

theorem topRowOf_update (hD : D.Normalized) (hM : span D = M) :
    topRowOf (Function.update h M t) D = topRowOf h D := by
  ext j
  simp only [topRowOf]
  have := col_castSucc_pos hD j
  rw [row_zero_eq_span hD, hM]
  exact letterOf_update h t M (by omega)

end Update

section Field

variable [Field L] {M l u : ℕ} {A B D : BetaDiagram (n + 1)}

theorem leftBlock_update (l u : ℤ) (h : ℕ → L) (t : L) (hD : D.Normalized) (hM : span D = M) :
    leftBlock l u (Function.update h M t) D = leftBlock l u h D := by
  unfold leftBlock
  rw [properMatrixOf_update h t M hD hM]

theorem rightBlock_update (l u : ℤ) (h : ℕ → L) (t : L) (hD : D.Normalized) (hM : span D = M) :
    rightBlock l u (Function.update h M t) D = rightBlock l u h D := by
  unfold rightBlock
  rw [properMatrixOf_update h t M hD hM]

theorem middleDet_update (l u : ℤ) (h : ℕ → L) (t : L) (hD : D.Normalized) (hM : span D = M) :
    middleDet l u (Function.update h M t) D = middleDet l u h D := by
  unfold middleDet middleBlock
  rw [properMatrixOf_update h t M hD hM]

theorem wholeTransfer_update (l u : ℤ) (h : ℕ → L) (t : L) (hD : D.Normalized)
    (hM : span D = M) :
    wholeTransfer l u (Function.update h M t) D = wholeTransfer l u h D := by
  unfold wholeTransfer
  rw [properMatrixOf_update h t M hD hM, topVecOf_update h t M hD hM, topRowOf_update h t M hD hM]

theorem outerValue_update (l u : ℤ) (h : ℕ → L) (t : L) (hD : D.Normalized) (hM : span D = M) :
    outerValue l u (Function.update h M t) D = outerValue l u h D := by
  unfold outerValue
  rw [properMatrixOf_update h t M hD hM, topVecOf_update h t M hD hM, topRowOf_update h t M hD hM]

/-- The factorization after replacing the top letter `h_M` by `t`: only the corner `(M, 0)`
sees it. -/
theorem schurOf_update_eq {l u : ℤ} (h : ℕ → L) (t : L) (hD : D.Normalized) (hM : span D = M)
    (hl0 : 0 ≤ l) (hlu : l ≤ u) (huM : u < (span D : ℤ)) (hl : boundaryHeight D l = 1)
    (hu : boundaryHeight D u = 1) (hT : (properMatrixOf h D).det ≠ 0) :
    schurOf (Function.update h M t) D = (-1) ^ n * ((leftBlock l u h D).det *
      middleDet l u h D * (rightBlock l u h D).det) *
      (t + outerValue l u h D - wholeTransfer l u h D) := by
  have hT' : (properMatrixOf (Function.update h M t) D).det ≠ 0 := by
    rwa [properMatrixOf_update h t M hD hM]
  rw [schurOf_eq_blocks _ hD hl0 hlu huM hl hu hT', leftBlock_update l u h t hD hM,
    middleDet_update l u h t hD hM, rightBlock_update l u h t hD hM,
    outerValue_update l u h t hD hM, wholeTransfer_update l u h t hD hM, hM]
  simp

namespace TransferHyp

variable (H : TransferHyp M l u A B)

include H

private theorem cut_facts_left :
    (0 : ℤ) ≤ l ∧ (l : ℤ) ≤ u ∧ (u : ℤ) < (span A : ℤ) := by
  refine ⟨by positivity, by exact_mod_cast H.le_cut, ?_⟩
  rw [H.span_left]; exact_mod_cast H.cut_lt_span

private theorem cut_facts_right :
    (0 : ℤ) ≤ l ∧ (l : ℤ) ≤ u ∧ (u : ℤ) < (span B : ℤ) := by
  refine ⟨by positivity, by exact_mod_cast H.le_cut, ?_⟩
  rw [H.span_right]; exact_mod_cast H.cut_lt_span

/-- **Factorization of `s_D` for both diagrams.**  Given nonsingular proper matrices, the
Jacobi–Trudi determinants of `A` and `B` are the same signed corner factor times the terminal
value, with the transfers `ρ_A`, `ρ_B` and the middle determinants the only differing data. -/
theorem schur_eq_of_transfer (h : ℕ → L) (hTA : (properMatrixOf h A).det ≠ 0)
    (hTB : (properMatrixOf h B).det ≠ 0) (hm : middleDet (l : ℤ) u h A = middleDet (l : ℤ) u h B)
    (hρ : wholeTransfer (l : ℤ) u h A = wholeTransfer (l : ℤ) u h B) :
    schurOf h A = schurOf h B := by
  obtain ⟨hl0, hlu, huM⟩ := H.cut_facts_left
  obtain ⟨hl0', hlu', huM'⟩ := H.cut_facts_right
  obtain ⟨hL, hR, hE⟩ := H.outer_eq h
  rw [schurOf_eq_blocks h H.normalized_left hl0 hlu huM (by exact_mod_cast H.height_left_l)
      (by exact_mod_cast H.height_left_u) hTA,
    schurOf_eq_blocks h H.normalized_right hl0' hlu' huM' (by exact_mod_cast H.height_right_l)
      (by exact_mod_cast H.height_right_u) hTB, hL, hR, hm, hE, hρ, H.span_left, H.span_right]

/-- If `s_A = s_B` persists when the top letter is replaced by an arbitrary value, the middle
determinants and the transfers agree.

**Differs from the paper's route.**  The paper extracts the coefficient of `h_M` from the
polynomial identity `s_A = s_B`, using that `h_M` occurs only at `(M, 0)`.  Here the identity is
specialized at the top letter `t = 0` and `t = 1`: by `schurOf_update_eq` both sides are
`κ_D (t + outer - ρ_D)`, so the difference of the two specializations gives `κ_A = κ_B` and the
`t = 0` specialization then gives `ρ_A = ρ_B`. -/
theorem transfer_of_schur_eq_free (h : ℕ → L) (hTA : (properMatrixOf h A).det ≠ 0)
    (hTB : (properMatrixOf h B).det ≠ 0)
    (hfree : ∀ t : L, schurOf (Function.update h M t) A = schurOf (Function.update h M t) B) :
    middleDet (l : ℤ) u h A = middleDet (l : ℤ) u h B ∧
      wholeTransfer (l : ℤ) u h A = wholeTransfer (l : ℤ) u h B := by
  obtain ⟨hl0, hlu, huM⟩ := H.cut_facts_left
  obtain ⟨hl0', hlu', huM'⟩ := H.cut_facts_right
  obtain ⟨hL, hR, hE⟩ := H.outer_eq h
  have kA := fun t => schurOf_update_eq (l := (l : ℤ)) (u := u) h t H.normalized_left
    H.span_left hl0 hlu huM (by exact_mod_cast H.height_left_l)
    (by exact_mod_cast H.height_left_u) hTA
  have kB := fun t => schurOf_update_eq (l := (l : ℤ)) (u := u) h t H.normalized_right
    H.span_right hl0' hlu' huM' (by exact_mod_cast H.height_right_l)
    (by exact_mod_cast H.height_right_u) hTB
  obtain ⟨nL, nmA, nR⟩ := blocks_det_ne_zero h H.normalized_left hl0 hlu huM
    (by exact_mod_cast H.height_left_l) (by exact_mod_cast H.height_left_u) hTA
  obtain ⟨-, nmB, -⟩ := blocks_det_ne_zero h H.normalized_right hl0' hlu' huM'
    (by exact_mod_cast H.height_right_l) (by exact_mod_cast H.height_right_u) hTB
  set dL := (leftBlock (l : ℤ) u h A).det
  set dR := (rightBlock (l : ℤ) u h A).det
  set E := outerValue (l : ℤ) u h A
  set mA := middleDet (l : ℤ) u h A
  set mB := middleDet (l : ℤ) u h B
  set ρA := wholeTransfer (l : ℤ) u h A
  set ρB := wholeTransfer (l : ℤ) u h B
  have e : ∀ t : L, (-1) ^ n * (dL * mA * dR) * (t + E - ρA) =
      (-1) ^ n * (dL * mB * dR) * (t + E - ρB) := by
    intro t
    have := hfree t
    rw [kA t, kB t, ← hL, ← hR, ← hE] at this
    exact this
  have e0 := e 0
  have e1 := e 1
  have hs : ((-1 : L) ^ n * (dL * dR)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (mul_ne_zero nL nR)
  have hm : mA = mB := by
    have : ((-1 : L) ^ n * (dL * dR)) * mA = ((-1 : L) ^ n * (dL * dR)) * mB := by
      linear_combination e1 - e0
    exact mul_left_cancel₀ hs this
  refine ⟨hm, ?_⟩
  rw [← hm] at e0
  have hk : (-1 : L) ^ n * (dL * mA * dR) ≠ 0 := by
    have : (-1 : L) ^ n * (dL * mA * dR) = ((-1 : L) ^ n * (dL * dR)) * mA := by ring
    rw [this]; exact mul_ne_zero hs nmA
  have := mul_left_cancel₀ hk e0
  linear_combination -this

end TransferHyp

end Field

end SkewCoframeRigidity.Transfer
