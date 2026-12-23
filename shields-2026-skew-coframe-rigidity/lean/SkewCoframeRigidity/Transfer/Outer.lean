/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Transfer.Factor

/-!
# The outside blocks of two diagrams with common end flags coincide

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The whole terminal transfer»
(`sec:periodic-exchange`, `sc:middle-transfer`).

For two normalized diagrams of common span `M` and row count `r` whose flags agree through `l`
and strictly after `u`, the block codes of the proper rows coincide, and `T_L`, `T_R`, `R`,
`f_L`, `f_R`, `a`, `c` coincide entrywise; hence `det T_L`, `det T_R` and the outer term of the
terminal value agree.  Nothing is claimed for `P_D`, `Q_D`, `f_D`, `b_D`, which involve the
middle flags.  Sorry-free.
-/

namespace SkewCoframeRigidity.Transfer

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Matrix

variable {L : Type*} {n : ℕ}

section Raw

variable [Field L]

/-- Raw form: data agreeing on the indices outside the middle block give equal outer terms and
equal outer determinants. -/
theorem outer_congr (T T' : Matrix (Fin n) (Fin n) L) (f f' φ φ' : Fin n → L)
    (b : Fin n → Fin 3) (hT : ∀ i j, b i ≠ 1 → b j ≠ 1 → T i j = T' i j)
    (hf : ∀ i, b i ≠ 1 → f i = f' i) (hφ : ∀ i, b i ≠ 1 → φ i = φ' i) :
    (cross T b 0 0).det = (cross T' b 0 0).det ∧ (cross T b 2 2).det = (cross T' b 2 2).det ∧
      outerTerm T f φ b = outerTerm T' f' φ' b := by
  have e00 : cross T b 0 0 = cross T' b 0 0 := by
    ext i j; exact hT _ _ (by rw [i.2]; decide) (by rw [j.2]; decide)
  have e22 : cross T b 2 2 = cross T' b 2 2 := by
    ext i j; exact hT _ _ (by rw [i.2]; decide) (by rw [j.2]; decide)
  have e20 : cross T b 2 0 = cross T' b 2 0 := by
    ext i j; exact hT _ _ (by rw [i.2]; decide) (by rw [j.2]; decide)
  have f0 : restr b 0 f = restr b 0 f' := by
    funext i; exact hf _ (by rw [i.2]; decide)
  have f2 : restr b 2 f = restr b 2 f' := by
    funext i; exact hf _ (by rw [i.2]; decide)
  have φ0 : restr b 0 φ = restr b 0 φ' := by
    funext i; exact hφ _ (by rw [i.2]; decide)
  have φ2 : restr b 2 φ = restr b 2 φ' := by
    funext i; exact hφ _ (by rw [i.2]; decide)
  refine ⟨by rw [e00], by rw [e22], ?_⟩
  simp only [outerTerm, leftSolve, e00, e22, e20, f0, f2, φ0, φ2]

end Raw

section Diagrams

variable {l u : ℤ} {A B : BetaDiagram (n + 1)}

theorem cutBlock_ne_one {l u x : ℤ} (h : cutBlock l u x ≠ 1) : x ≤ l ∨ u < x := by
  unfold cutBlock at h
  split_ifs at h with h1 h2
  · exact Or.inl h1
  · exact absurd rfl h
  · exact Or.inr (by omega)

/-- A proper row outside the middle block carries the same flag in both diagrams. -/
theorem row_eq_of_rowBlock_ne_one (hF : FlagsAgree l u A B) (i : Fin n)
    (hi : rowBlock l u A i ≠ 1) : A.row i.succ = B.row i.succ := by
  rcases cutBlock_ne_one hi with h | h
  · exact row_eq_of_flagsAgree_le hF _ h
  · exact row_eq_of_flagsAgree_gt hF _ h

/-- A proper column outside the middle block carries the same flag in both diagrams, given
square diagonal blocks. -/
theorem col_eq_of_rowBlock_ne_one (hF : FlagsAgree l u A B)
    (hsq : rowBlock l u A = colBlock l u A) (j : Fin n) (hj : rowBlock l u A j ≠ 1) :
    A.col j.castSucc = B.col j.castSucc := by
  have : cutBlock l u (A.col j.castSucc) ≠ 1 := by
    have e : colBlock l u A j = cutBlock l u (A.col j.castSucc) := rfl
    rw [← e, ← congrFun hsq j]; exact hj
  rcases cutBlock_ne_one this with h | h
  · exact col_eq_of_flagsAgree_le hF _ h
  · exact col_eq_of_flagsAgree_gt hF _ h

end Diagrams

/-- The standing hypotheses of `sc:middle-transfer`: connected normalized diagrams `A`, `B` of
common row count `n + 1`, `A` of span `M` and of height one at `l` and `u` (`0 ≤ l ≤ u < M`), whose
row and column flags agree through `l` and strictly after `u`.  That `B` is normalized, has span
`M` and has height one at `l` and `u` follows from these (`TransferHyp.normalized_right`,
`TransferHyp.span_right`, `TransferHyp.height_right_l`, `TransferHyp.height_right_u`). -/
structure TransferHyp (M l u : ℕ) (A B : BetaDiagram (n + 1)) : Prop where
  connected_left : A.Connected
  connected_right : B.Connected
  normalized_left : A.Normalized
  span_left : span A = M
  le_cut : l ≤ u
  cut_lt_span : u < M
  agree : FlagsAgree (l : ℤ) (u : ℤ) A B
  height_left_l : boundaryHeight A l = 1
  height_left_u : boundaryHeight A u = 1

namespace TransferHyp

variable {M l u : ℕ} {A B : BetaDiagram (n + 1)} (H : TransferHyp M l u A B)

include H

/-- The height at `l` of `B` is one: heights through `l` are determined by the flags through `l`. -/
theorem height_right_l : boundaryHeight B l = 1 := by
  rw [← H.agree.boundaryHeight_eq_at_left]; exact H.height_left_l

/-- The height at `u` of `B` is one. -/
theorem height_right_u : boundaryHeight B u = 1 := by
  rw [← H.agree.boundaryHeight_eq_at_right]; exact H.height_left_u

/-- `B` is normalized: its column flags through `l ≥ 0` are those of `A`, so `0` is its least
column flag. -/
theorem normalized_right : B.Normalized := by
  intro _
  have hl0 : (0 : ℤ) ≤ l := by positivity
  have h0A : (0 : ℤ) ∈ (colFlags A).filter (· ≤ (l : ℤ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Fin.last n, Finset.mem_univ _,
      col_last_eq_zero H.normalized_left⟩, hl0⟩
  rw [H.agree.col_le] at h0A
  obtain ⟨j0, -, hj0⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h0A).1
  have hnn : ∀ j, 0 ≤ B.col j := by
    intro j
    by_contra hneg
    push Not at hneg
    have hmem : B.col j ∈ (colFlags B).filter (· ≤ (l : ℤ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, by omega⟩
    rw [← H.agree.col_le] at hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hmem).1
    have := A.col_strictAnti.antitone (Fin.le_last i)
    rw [col_last_eq_zero H.normalized_left] at this
    omega
  have h1 := B.col_strictAnti.antitone (Fin.le_last j0)
  have h2 := hnn (Fin.last n)
  have e : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
  rw [e]
  omega

/-- `B` has span `M`: the rows after `u` are those of `A`, and `M` is the top row of `A`. -/
theorem span_right : span B = M := by
  have hM : (u : ℤ) < M := by exact_mod_cast H.cut_lt_span
  have hrowA := row_zero_eq_span H.normalized_left
  rw [H.span_left] at hrowA
  have h1 : (M : ℤ) ∈ (rowFlags B).filter ((u : ℤ) < ·) := by
    rw [← H.agree.row_gt]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hrowA⟩, hM⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
  have h2 := B.row_strictAnti.antitone (Fin.zero_le i)
  have h3 : B.row 0 ∈ (rowFlags A).filter ((u : ℤ) < ·) := by
    rw [H.agree.row_gt]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, by omega⟩
  obtain ⟨i', -, hi'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h3).1
  have h4 := A.row_strictAnti.antitone (Fin.zero_le i')
  have h5 := row_zero_eq_span H.normalized_right
  have : (span B : ℤ) = M := by omega
  exact_mod_cast this

end TransferHyp

/-- The height-one hypotheses on `B`, its normalization and its span follow from the hypotheses on
`A`.  No consumer in this development: the hypothesis bundle of `sc:middle-transfer` already omits
those four. -/
theorem TransferHyp.of_left_heights {M l u : ℕ} {A B : BetaDiagram (n + 1)}
    (hA : A.Connected) (hB : B.Connected) (nA : A.Normalized)
    (sA : span A = M) (hlu : l ≤ u) (huM : u < M)
    (hF : FlagsAgree (l : ℤ) (u : ℤ) A B) (hl : boundaryHeight A l = 1)
    (hu : boundaryHeight A u = 1) : TransferHyp M l u A B :=
  ⟨hA, hB, nA, sA, hlu, huM, hF, hl, hu⟩

namespace TransferHyp

variable {M l u : ℕ} {A B : BetaDiagram (n + 1)} (H : TransferHyp M l u A B)

include H

theorem rowBlock_eq : rowBlock (l : ℤ) u A = rowBlock (l : ℤ) u B :=
  SkewCoframeRigidity.Transfer.rowBlock_eq H.agree

/-- The diagonal blocks of `A` are square. -/
theorem square_left : rowBlock (l : ℤ) u A = colBlock (l : ℤ) u A :=
  rowBlock_eq_colBlock H.normalized_left (by positivity) (by exact_mod_cast H.le_cut)
    (by rw [H.span_left]; exact_mod_cast H.cut_lt_span) H.height_left_l H.height_left_u

/-- The diagonal blocks of `B` are square (the statement of `square_left` for `B`, part of the
paper's claim that all three diagonal blocks are square; no consumer in this development). -/
theorem square_right : rowBlock (l : ℤ) u B = colBlock (l : ℤ) u B :=
  rowBlock_eq_colBlock H.normalized_right (by positivity) (by exact_mod_cast H.le_cut)
    (by rw [H.span_right]; exact_mod_cast H.cut_lt_span) H.height_right_l H.height_right_u

/-- `T_L`, `T_R`, `R`, `f_L`, `f_R`, `a`, `c` coincide, so `det T_L`, `det T_R` and the outer
term agree. -/
theorem outer_eq [Field L] (h : ℕ → L) :
    (leftBlock (l : ℤ) u h A).det = (leftBlock (l : ℤ) u h B).det ∧
      (rightBlock (l : ℤ) u h A).det = (rightBlock (l : ℤ) u h B).det ∧
      outerValue (l : ℤ) u h A = outerValue (l : ℤ) u h B := by
  have hb := H.rowBlock_eq
  have hsq := H.square_left
  unfold leftBlock rightBlock outerValue
  rw [← hb]
  apply outer_congr
  · intro i j hi hj
    simp only [properMatrixOf, Matrix.of_apply]
    rw [row_eq_of_rowBlock_ne_one H.agree i hi, col_eq_of_rowBlock_ne_one H.agree hsq j hj]
  · intro i _
    simp only [topVecOf]
    rw [row_eq_of_rowBlock_ne_one H.agree i ‹_›, col_last_eq_zero H.normalized_left,
      col_last_eq_zero H.normalized_right]
  · intro j hj
    simp only [topRowOf]
    rw [row_zero_eq_span H.normalized_left, row_zero_eq_span H.normalized_right, H.span_left,
      H.span_right, col_eq_of_rowBlock_ne_one H.agree hsq j hj]

end TransferHyp

end SkewCoframeRigidity.Transfer
