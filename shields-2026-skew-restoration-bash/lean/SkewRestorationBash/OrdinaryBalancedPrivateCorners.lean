/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedPrivate

/-!
# Physical private corners at the greatest changing offset

The original own unit lower gauge is shared by all private windows of one
reading. It fixes the extremal entries of their difference, even if the
individual windows have wider upper support.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewAreaInduction (profileBetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast)

variable {K : Type*} [Field K] {N d B : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) K

private theorem lower_mul_greatest_diagonal (L A : Mat) (hL : Matrix.IsLowerTriangular L)
    (hDiag : ∀ i, L i i = 1) (hA : ∀ i j : Fin d, i.val + B < j.val → A i j = 0) :
    (∀ i j : Fin d, i.val + B < j.val → (L * A) i j = 0) ∧
      ∀ i j : Fin d, j.val = i.val + B → (L * A) i j = A i j := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply, Finset.sum_eq_zero]
    intro k _
    by_cases hk : i < k
    · rw [show L i k = 0 from hL hk, zero_mul]
    · have hki := Fin.le_def.mp (le_of_not_gt hk)
      rw [hA k j (by omega), mul_zero]
  · intro i j hij
    rw [Matrix.mul_apply, Finset.sum_eq_single i, hDiag i, one_mul]
    · intro k _ hk
      by_cases h : i < k
      · rw [show L i k = 0 from hL h, zero_mul]
      · have hl : k < i := lt_of_le_of_ne (le_of_not_gt h) hk
        have hv := Fin.lt_def.mp hl
        rw [hA k j (by omega), mul_zero]
    · exact fun hi => (hi (Finset.mem_univ _)).elim

private theorem greatest_diagonal_mul_lower (A L : Mat) (hL : Matrix.IsLowerTriangular L)
    (hDiag : ∀ i, L i i = 1) (hA : ∀ i j : Fin d, i.val + B < j.val → A i j = 0) :
    (∀ i j : Fin d, i.val + B < j.val → (A * L) i j = 0) ∧
      ∀ i j : Fin d, j.val = i.val + B → (A * L) i j = A i j := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply, Finset.sum_eq_zero]
    intro k _
    by_cases hk : k < j
    · rw [show L k j = 0 from hL hk, mul_zero]
    · have hjk := Fin.le_def.mp (le_of_not_gt hk)
      rw [hA i k (by omega), zero_mul]
  · intro i j hij
    rw [Matrix.mul_apply, Finset.sum_eq_single j, hDiag j, mul_one]
    · intro k _ hk
      by_cases h : k < j
      · rw [show L k j = 0 from hL h, mul_zero]
      · have hl : j < k := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hk)
        have hv := Fin.lt_def.mp hl
        rw [hA i k (by omega), zero_mul]
    · exact fun hj => (hj (Finset.mem_univ _)).elim

private theorem toeplitz_lower_unit_diagonal (g : ℕ → K) (h : g 0 = 1) :
    Matrix.IsLowerTriangular (Shields.toeplitzLower g d) ∧
      ∀ i : Fin d, Shields.toeplitzLower g d i i = 1 := by
  constructor
  · intro i j hij
    change i < j at hij
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (Fin.lt_def.mp hij))]
  · intro i
    simp only [Shields.toeplitzLower_apply, le_refl, ite_true, Nat.sub_self, h]

private theorem ordinary_gauge_undo (G : Matˣ) (A : Mat) :
    (↑G : Mat) * normalizedInverse G A * (↑G⁻¹ : Mat) = A := by
  unfold normalizedInverse
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
    Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- On the greatest offset of a normalized difference, undoing the common own
Toeplitz gauge changes neither the support bound nor a single extremal entry. -/
theorem ordinary_balanced_raw_greatest_diagonal (g : ℕ → K) (hg : g 0 = 1) (P R : Mat)
    (h : ∀ i j : Fin d, i.val + B < j.val →
      (normalizedInverse (toeplitzGaugeUnit d hg) R -
        normalizedInverse (toeplitzGaugeUnit d hg) P) i j = 0) :
    (∀ i j : Fin d, i.val + B < j.val → (R - P) i j = 0) ∧
      ∀ i j : Fin d, j.val = i.val + B →
        (normalizedInverse (toeplitzGaugeUnit d hg) R -
          normalizedInverse (toeplitzGaugeUnit d hg) P) i j = (R - P) i j := by
  let G := toeplitzGaugeUnit d hg
  let X := normalizedInverse G R - normalizedInverse G P
  have hG : Matrix.IsLowerTriangular (↑G : Mat) ∧ ∀ i : Fin d, (↑G : Mat) i i = 1 :=
    toeplitz_lower_unit_diagonal g hg
  have hI : Matrix.IsLowerTriangular (↑G⁻¹ : Mat) ∧ ∀ i : Fin d, (↑G⁻¹ : Mat) i i = 1 :=
    toeplitz_lower_unit_diagonal (Shields.recipCoeff g) (Shields.recipCoeff_zero g)
  have hR : (↑G : Mat) * X * (↑G⁻¹ : Mat) = R - P := by
    simp only [X, mul_sub, sub_mul, ordinary_gauge_undo]
  have h₁ := lower_mul_greatest_diagonal (B := B) (↑G : Mat) X hG.1 hG.2 h
  have h₂ := greatest_diagonal_mul_lower ((↑G : Mat) * X) (↑G⁻¹ : Mat) hI.1 hI.2 h₁.1
  rw [hR] at h₂
  exact ⟨h₂.1, fun i j hij => ((h₂.2 i j hij).trans (h₁.2 i j hij)).symm⟩

/-- The literal raw proper inverse underlying the original normalized read. -/
noncomputable def ordinaryPrivateRaw (D : NoTailRead N) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) CohField :=
  let P := (cellProfile D.diagram).2
  embeddedNegativeInverse (wholeProperRows P D.top) (wholeProperCols P D.top) (wholeProperInverse P)

/-- An actual square cut gives the northeast zero rectangle in the literal
raw inverse before applying the common own creation gauge. -/
theorem ordinary_private_raw_cut (D : NoTailRead N) {l : ℕ}
    (h : HasPhysicalSquareCutBefore D.diagram l) :
    ordinarySeatCut (ordinaryPrivateRaw D) l := by
  let P := (cellProfile D.diagram).2
  let r := wholeProperRows P D.top
  let c := wholeProperCols P D.top
  let V := wholeProperInverse P
  have hflag : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) l := by
    intro i
    have hr := rowPos_cast (profileBetaDiagram P) i
    have hc := colPos_cast (profileBetaDiagram P) i
    change (rowPos (profileBetaDiagram P) i : ℤ) =
      wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
    change (colPos (profileBetaDiagram P) i : ℤ) =
      wholeProperColFlags P i - P.zeta (Fin.last _) at hc
    rw [P.zeta_last, sub_zero] at hr hc
    have hr' : (r i).val = rowPos (profileBetaDiagram P) i := by
      exact_mod_cast (whole_proper_row_int P D.top i).trans hr.symm
    have hc' : (c i).val = colPos (profileBetaDiagram P) i := by
      exact_mod_cast (whole_proper_col_int P D.top i).trans hc.symm
    change (r i).val < l ↔ (c i).val < l
    rw [hr', hc']
    exact h i
  exact ordinary_raw_cut_of_square_flags r c V (whole_proper_inverse_laws P D.top).2 l hflag

/-- The original raw and its own normalization have the same two physical
square cuts. Restriction uses the original creation series, not a new solve. -/
theorem ordinary_private_raw_window (D : NoTailRead N) {a : ℕ} (ha : a + d ≤ N + 1)
    (h₀ : HasPhysicalSquareCutBefore D.diagram a)
    (h₁ : HasPhysicalSquareCutBefore D.diagram (a + d)) :
    let g := wholeCreationCoefficients (cellProfile D.diagram).2 D.top
    ∃ hg : g 0 = 1, noTailWindow D a d = normalizedInverse (toeplitzGaugeUnit d hg)
      ((ordinaryPrivateRaw D).submatrix (strideWindow ha) (strideWindow ha)) := by
  intro g
  let P := (cellProfile D.diagram).2
  let r := wholeProperRows P D.top
  let c := wholeProperCols P D.top
  let V := wholeProperInverse P
  have hg : g 0 = 1 := embedded_creation_coefficient_zero r c V (whole_proper_cols_ne_zero P D.top)
  refine ⟨hg, ?_⟩
  have hQ : noTailWindow D a d =
      (normalizedInverse (toeplitzGaugeUnit (N + 1) hg) (ordinaryPrivateRaw D)).submatrix
        (strideWindow ha) (strideWindow ha) := dite_eq_left ha
  rw [hQ, ordinary_normalized_window _ ha g hg (ordinary_private_raw_cut D h₀)
    (ordinary_private_raw_cut D h₁)]

/-- At a greatest physical private displacement, the actual original normalized
increment is the literal difference of raw inverse entries on that diagonal. -/
theorem ordinary_balanced_actual_raw_diagonal (D : NoTailRead N) {a b : ℕ}
    (ha : a + d ≤ N + 1) (hb : b + d ≤ N + 1)
    (a₀ : HasPhysicalSquareCutBefore D.diagram a)
    (a₁ : HasPhysicalSquareCutBefore D.diagram (a + d))
    (b₀ : HasPhysicalSquareCutBefore D.diagram b)
    (b₁ : HasPhysicalSquareCutBefore D.diagram (b + d))
    (h : BalancedPrivateUpperCut B (noTailWindow D b d - noTailWindow D a d)) :
    let P := (ordinaryPrivateRaw D).submatrix (strideWindow ha) (strideWindow ha)
    let R := (ordinaryPrivateRaw D).submatrix (strideWindow hb) (strideWindow hb)
    BalancedPrivateUpperCut B (R - P) ∧
      ∀ i j : Fin d, j.val = i.val + B →
        (noTailWindow D b d - noTailWindow D a d) i j = (R - P) i j := by
  intro P R
  obtain ⟨hg, hP⟩ := ordinary_private_raw_window D ha a₀ a₁
  obtain ⟨_, hR⟩ := ordinary_private_raw_window D hb b₀ b₁
  rw [hP, hR] at h ⊢
  exact ordinary_balanced_raw_greatest_diagonal _ hg P R h

/-- On a physically placed connected square, the actual original raw window
is its entire embedded inverse in the literal profile. Both complete words
are compared at the original coordinates before removing the common gauge. -/
theorem ordinary_private_raw_connected_window (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) {a w : ℕ} (ha : 0 < a) (hW : a + (w + 1) ≤ N + 1)
    (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    {U : Diagram} (hU : IsConnectedSkew U) (hspan : span U = w)
    (hTop : (cellProfile U).2.xi 0 = (w : ℤ))
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k) :
    (ordinaryPrivateRaw D).submatrix (strideWindow hW) (strideWindow hW) =
      noTailIntrinsicInverse (cellProfile U).2 hTop := by
  obtain ⟨hg, hgauge⟩ := ordinary_private_raw_window D hW c₀ c₁
  let G := toeplitzGaugeUnit (w + 1) hg
  have hNorm := ordinary_no_tail_actual_panel_inverse D hD ha hW c₀ c₁ hU hspan hTop hword
  change D.Q.submatrix (strideWindow hW) (strideWindow hW) =
    normalizedInverse G (noTailIntrinsicInverse (cellProfile U).2 hTop) at hNorm
  rw [noTailWindow, dite_eq_left hW] at hgauge
  have hEq :
      normalizedInverse G ((ordinaryPrivateRaw D).submatrix (strideWindow hW) (strideWindow hW)) =
        normalizedInverse G (noTailIntrinsicInverse (cellProfile U).2 hTop) :=
    hgauge.symm.trans hNorm
  let undo (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :=
    (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) * M *
      (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
  have h := congrArg undo hEq
  simpa only [undo, ordinary_gauge_undo] using h

end SkewRestorationBash
