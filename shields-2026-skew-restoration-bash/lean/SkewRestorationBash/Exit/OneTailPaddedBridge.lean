/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailColumnReplace
import SkewRestorationBash.Exit.OneTailPaddedDuality
import SkewRestorationBash.Exit.OneTailTerminalReflect
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPadded

/-!
# The padded whole cap restricts to the unpadded whole cap

The padded normalized inverse of a profile on the seats \(0,\dots,n+1\), restricted to the first
\(n+1\) seats, is the normalized inverse of the whole cap on \(0,\dots,n\).  The embedded negative
inverse has no output or input at the new seat, the creation column agrees below it, and a lower
triangular Toeplitz gauge restricts to the Toeplitz gauge of the same sequence.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Generic

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Restricting a conjugation by lower triangular matrices to the first seats, when the middle
matrix has no last row or column. -/
theorem conj_restrict_castSucc (Gi Ga P : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) K)
    (hGi : ∀ i j : Fin (n + 1 + 1), i < j → Gi i j = 0)
    (hrow : ∀ j, P (Fin.last (n + 1)) j = 0) (hcol : ∀ i, P i (Fin.last (n + 1)) = 0) :
    (Gi * P * Ga).submatrix Fin.castSucc Fin.castSucc =
      Gi.submatrix Fin.castSucc Fin.castSucc * P.submatrix Fin.castSucc Fin.castSucc *
        Ga.submatrix Fin.castSucc Fin.castSucc := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have h1 : ∀ i' : Fin (n + 1), Gi i'.castSucc (Fin.last (n + 1)) = 0 := fun i' =>
    hGi _ _ (Fin.castSucc_lt_last i')
  simp [h1, hcol, hrow]

/-- A lower Toeplitz matrix restricts to the lower Toeplitz matrix of the same sequence. -/
theorem toeplitz_restrict_castSucc (a : ℕ → K) :
    (Shields.toeplitzLower a (n + 1 + 1)).submatrix Fin.castSucc Fin.castSucc =
      Shields.toeplitzLower a (n + 1) := by
  ext i j
  simp [Shields.toeplitzLower_apply]

theorem toeplitz_congr_le (a b : ℕ → K) (h : ∀ k ≤ n, a k = b k) :
    Shields.toeplitzLower a (n + 1) = Shields.toeplitzLower b (n + 1) := by
  ext i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases hij : j.val ≤ i.val
  · simp only [hij, if_true]
    exact h _ (by have := i.isLt; omega)
  · simp [hij]

theorem toeplitz_lower_zero (a : ℕ → K) {m : ℕ} (i j : Fin m) (h : i < j) :
    Shields.toeplitzLower a m i j = 0 := by
  rw [Shields.toeplitzLower_apply, if_neg (by exact not_le.mpr h)]

end Generic

/-- The entries of the embedded negative inverse, with separate row and column index types. -/
theorem embeddedNegativeInverse_entry' {ι I J K : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    [Fintype J] [CommRing K] (r : I ↪ ι) (c : J ↪ ι) (V : Matrix J I K) (a b : ι) :
    embeddedNegativeInverse r c V a b =
      -∑ j, ∑ i, (if c j = a then 1 else 0) * V j i * (if r i = b then 1 else 0) := by
  classical
  change (-(((1 : Matrix ι ι K).submatrix c id)ᵀ * V * (1 : Matrix ι ι K).submatrix r id)) a b = _
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id, Matrix.one_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]

section Padded

variable {n r : ℕ}

/-- Padding adds no output or input at the new seat, and agrees below it. -/
theorem padded_embedded_restrict' {I J : Type*} [Fintype I] [Fintype J]
    (rows : I ↪ Fin (n + 1)) (cols : J ↪ Fin (n + 1)) (B : Matrix J I CohField) (i j : Fin (n + 1)) :
    embeddedNegativeInverse (rows.trans Fin.castSuccEmb) (cols.trans Fin.castSuccEmb) B
      i.castSucc j.castSucc = embeddedNegativeInverse rows cols B i j := by
  classical
  rw [embeddedNegativeInverse_entry', embeddedNegativeInverse_entry']
  simp [Fin.castSucc_inj]

theorem padded_embedded_last_row' {I J : Type*} [Fintype I] [Fintype J]
    (rows : I ↪ Fin (n + 1)) (cols : J ↪ Fin (n + 1)) (B : Matrix J I CohField)
    (j : Fin (n + 1 + 1)) :
    embeddedNegativeInverse (rows.trans Fin.castSuccEmb) (cols.trans Fin.castSuccEmb) B
      (Fin.last (n + 1)) j = 0 := by
  classical
  rw [embeddedNegativeInverse_entry']
  have : ∀ a : J, ¬ ((cols.trans Fin.castSuccEmb) a = Fin.last (n + 1)) := fun a h => by
    have := congrArg Fin.val h
    simp at this
    have := (cols a).isLt
    omega
  simp [this]

theorem padded_embedded_last_col' {I J : Type*} [Fintype I] [Fintype J]
    (rows : I ↪ Fin (n + 1)) (cols : J ↪ Fin (n + 1)) (B : Matrix J I CohField)
    (i : Fin (n + 1 + 1)) :
    embeddedNegativeInverse (rows.trans Fin.castSuccEmb) (cols.trans Fin.castSuccEmb) B
      i (Fin.last (n + 1)) = 0 := by
  classical
  rw [embeddedNegativeInverse_entry']
  have : ∀ a : I, ¬ ((rows.trans Fin.castSuccEmb) a = Fin.last (n + 1)) := fun a h => by
    have := congrArg Fin.val h
    simp at this
    have := (rows a).isLt
    omega
  simp [this]

/-- The creation columns of the padded and unpadded boards agree below the new seat. -/
theorem padded_creation_restrict {I J : Type*} [Fintype I] [Fintype J]
    (rows : I ↪ Fin (n + 1)) (cols : J ↪ Fin (n + 1)) (B : Matrix J I CohField)
    (k : Fin (n + 1)) :
    creationColumn (embeddedNegativeInverse (rows.trans Fin.castSuccEmb)
        (cols.trans Fin.castSuccEmb) B) (physicalRawMatrix (n + 1 + 1))
        (Pi.single 0 1) k.castSucc =
      creationColumn (embeddedNegativeInverse rows cols B) (physicalRawMatrix (n + 1))
        (Pi.single 0 1) k := by
  classical
  have hy : ∀ b' : Fin (n + 1),
      (physicalRawMatrix (n + 1 + 1) *ᵥ (Pi.single 0 1 : Fin (n + 1 + 1) → CohField)) b'.castSucc =
        (physicalRawMatrix (n + 1) *ᵥ (Pi.single 0 1 : Fin (n + 1) → CohField)) b' := by
    intro b'
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    simp only [Matrix.col_apply]
    rw [physical_raw_matrix_apply, physical_raw_matrix_apply]
    rfl
  have key : ∀ (Pp : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) CohField)
      (P : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField) (yp : Fin (n + 1 + 1) → CohField)
      (y : Fin (n + 1) → CohField) (k : Fin (n + 1)),
      (∀ b', Pp k.castSucc b'.castSucc = P k b') → Pp k.castSucc (Fin.last (n + 1)) = 0 →
      (∀ b', yp b'.castSucc = y b') → (Pp *ᵥ yp) k.castSucc = (P *ᵥ y) k := by
    intro Pp P yp y k hP hlast hyy
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hlast, zero_mul, add_zero, hP,
      hyy]
  unfold creationColumn
  simp only [Pi.add_apply]
  congr 1
  · simp [Pi.single_apply]
  · refine key _ _ _ _ k (fun b' => padded_embedded_restrict' rows cols B k b')
      (padded_embedded_last_col' rows cols B k.castSucc) ?_
    intro b'
    exact hy b'

/-- **The padded normalized whole restricts to the unpadded normalized whole.** -/
theorem padded_normalized_castSucc (P : Profile r) (hP : P.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (paddedWholeCoframeCap P hP).normalized.submatrix Fin.castSucc Fin.castSucc =
      (wholePhysicalCoframeCap P hP).normalized := by
  classical
  let rows := wholeProperRows P hP
  let cols := wholeProperCols P hP
  let Bm := wholeProperInverse P
  let Er := embeddedNegativeInverse rows cols Bm
  let Ep := embeddedNegativeInverse (rows.trans Fin.castSuccEmb) (cols.trans Fin.castSuccEmb) Bm
  have hrne : ∀ x : Fin r, (rows.trans Fin.castSuccEmb) x ≠ 0 := fun x h =>
    whole_proper_rows_ne_zero P hP x (Fin.ext (by simpa using congrArg Fin.val h))
  have hcne : ∀ x : Fin r, (cols.trans Fin.castSuccEmb) x ≠ 0 := fun x h =>
    whole_proper_cols_ne_zero P hP x (Fin.ext (by simpa using congrArg Fin.val h))
  have hraw : (physicalRawMatrix (n + 1 + 1)).submatrix (rows.trans Fin.castSuccEmb)
      (cols.trans Fin.castSuccEmb) =
      (physicalRawMatrix (n + 1)).submatrix rows cols := by
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [physical_raw_matrix_apply, physical_raw_matrix_apply]
    rfl
  obtain ⟨hAB, hBA⟩ := whole_proper_inverse_laws P hP
  have hpAB : (physicalRawMatrix (n + 1 + 1)).submatrix (rows.trans Fin.castSuccEmb)
      (cols.trans Fin.castSuccEmb) * Bm = 1 := by rw [hraw]; exact hAB
  have hpBA : Bm * (physicalRawMatrix (n + 1 + 1)).submatrix (rows.trans Fin.castSuccEmb)
      (cols.trans Fin.castSuccEmb) = 1 := by rw [hraw]; exact hBA
  -- unpadded side
  let U := wholePhysicalCoframeCap P hP
  have hUn : U.negativeInverse = Er :=
    (physical_coframe_cap_of_embeddings_preserves rows cols Bm
      (fun ⟨i, hi⟩ => whole_proper_rows_ne_zero P hP i hi)
      (fun ⟨i, hi⟩ => whole_proper_cols_ne_zero P hP i hi) hAB hBA).2.2
  have hg0 : columnCoefficients (creationColumn Er (physicalRawMatrix (n + 1)) (Pi.single 0 1)) 0
      = 1 := embedded_creation_coefficient_zero rows cols Bm (whole_proper_cols_ne_zero P hP)
  have hUg : U.gauge = toeplitzGaugeUnit (n + 1)
      (a := columnCoefficients (creationColumn Er (physicalRawMatrix (n + 1)) (Pi.single 0 1)))
      hg0 := by
    apply Units.ext
    change Shields.toeplitzLower (columnCoefficients (creationColumn U.negativeInverse
      (physicalRawMatrix (n + 1)) (Pi.single 0 1))) (n + 1) = _
    rw [hUn]; rfl
  -- padded side
  let A := paddedWholeCoframeCap P hP
  have hAn : A.negativeInverse = Ep :=
    (physical_coframe_cap_of_embeddings_preserves (rows.trans Fin.castSuccEmb)
      (cols.trans Fin.castSuccEmb) Bm (fun ⟨i, hi⟩ => hrne i hi) (fun ⟨i, hi⟩ => hcne i hi)
      hpAB hpBA).2.2
  have hp0 : columnCoefficients (creationColumn Ep (physicalRawMatrix (n + 1 + 1))
      (Pi.single 0 1)) 0 = 1 :=
    embedded_creation_coefficient_zero (rows.trans Fin.castSuccEmb) (cols.trans Fin.castSuccEmb)
      Bm hcne
  have hAg : A.gauge = toeplitzGaugeUnit (n + 1 + 1)
      (a := columnCoefficients (creationColumn Ep (physicalRawMatrix (n + 1 + 1))
        (Pi.single 0 1))) hp0 := by
    apply Units.ext
    change Shields.toeplitzLower (columnCoefficients (creationColumn A.negativeInverse
      (physicalRawMatrix (n + 1 + 1)) (Pi.single 0 1))) (n + 1 + 1) = _
    rw [hAn]; rfl
  set gp := columnCoefficients (creationColumn Ep (physicalRawMatrix (n + 1 + 1)) (Pi.single 0 1))
    with hgp
  set gu := columnCoefficients (creationColumn Er (physicalRawMatrix (n + 1)) (Pi.single 0 1))
    with hgu
  have hgk : ∀ k ≤ n, gp k = gu k := by
    intro k hk
    have h1 : k < n + 1 + 1 := by omega
    have h2 : k < n + 1 := by omega
    simp only [hgp, hgu, columnCoefficients, dif_pos h1, dif_pos h2]
    exact padded_creation_restrict rows cols Bm ⟨k, h2⟩
  have hUU : toeplitzGaugeUnit (n + 1) (a := gp) hp0 = toeplitzGaugeUnit (n + 1) (a := gu) hg0 :=
    Units.ext (toeplitz_congr_le gp gu hgk)
  have hEp : Ep.submatrix Fin.castSucc Fin.castSucc = Er := by
    ext i j
    exact padded_embedded_restrict' rows cols Bm i j
  calc (paddedWholeCoframeCap P hP).normalized.submatrix Fin.castSucc Fin.castSucc
      = (Shields.toeplitzLower (Shields.recipCoeff gp) (n + 1 + 1) * Ep *
          Shields.toeplitzLower gp (n + 1 + 1)).submatrix Fin.castSucc Fin.castSucc := by
        change (normalizedInverse A.gauge A.negativeInverse).submatrix _ _ = _
        rw [hAg, hAn]; rfl
    _ = Shields.toeplitzLower (Shields.recipCoeff gp) (n + 1) * Er *
          Shields.toeplitzLower gp (n + 1) := by
        rw [conj_restrict_castSucc _ _ _ (fun i j h => toeplitz_lower_zero _ i j h)
          (padded_embedded_last_row' rows cols Bm) (padded_embedded_last_col' rows cols Bm),
          toeplitz_restrict_castSucc, toeplitz_restrict_castSucc, hEp]
    _ = normalizedInverse (toeplitzGaugeUnit (n + 1) (a := gp) hp0) Er := rfl
    _ = normalizedInverse (toeplitzGaugeUnit (n + 1) (a := gu) hg0) Er := by rw [hUU]
    _ = (wholePhysicalCoframeCap P hP).normalized := by
        change _ = normalizedInverse U.gauge U.negativeInverse
        rw [hUg, hUn]

/-- A genuine cut of the whole proper flags is a cut of the padded negative inverse. -/
theorem padded_negativeInverse_cut (P : Profile r) (hP : P.xi 0 = ((n + 1 : ℕ) : ℤ)) (L : ℕ)
    (hc : HasSquareCutBefore (fun i => (wholeProperRows P hP i).val)
      (fun j => (wholeProperCols P hP j).val) L) :
    ordinarySeatCut (paddedWholeCoframeCap P hP).negativeInverse L := by
  classical
  rw [padded_negativeInverse_eq P hP]
  have hraw : (physicalRawMatrix (n + 1 + 1)).submatrix ((wholeProperRows P hP).trans Fin.castSuccEmb)
      ((wholeProperCols P hP).trans Fin.castSuccEmb) =
      (physicalRawMatrix (n + 1)).submatrix (wholeProperRows P hP) (wholeProperCols P hP) := by
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [physical_raw_matrix_apply, physical_raw_matrix_apply]
    rfl
  exact ordinary_raw_cut_of_square_flags _ _ (wholeProperInverse P)
    (by rw [hraw]; exact (whole_proper_inverse_laws P hP).2) L hc

/-- A window inside the unpadded range reads the same in the padded and unpadded normalized
wholes. -/
theorem padded_window_eq_unpadded (P : Profile r) (hP : P.xi 0 = ((n + 1 : ℕ) : ℤ)) {w a : ℕ}
    (hA' : a + (w + 1) ≤ n + 1 + 1) (hA : a + (w + 1) ≤ n + 1) :
    (paddedWholeCoframeCap P hP).normalized.submatrix (strideWindow hA') (strideWindow hA') =
      (wholePhysicalCoframeCap P hP).normalized.submatrix (strideWindow hA) (strideWindow hA) := by
  rw [← padded_normalized_castSucc P hP]
  ext x y
  rfl

/-- **The terminal half-turn, in unpadded form.**  For a reading with \(n+1=Mp+w\), the padded
forward window at \(Mp\) (which ends at the padded seat) turns into the unpadded cap window of the
half-turned reading at \(0\), under the gauge turn of the two own creation series.  The genuine seat
cuts are the forward cut at \(Mp\) and the turned cut at \(w+1\), on the padded negative inverses
(see `padded_negativeInverse_cut`). -/
theorem terminal_turn_bridge (P : Profile r) (h : P.xi 0 = ((n + 1 : ℕ) : ℤ)) {w M p : ℕ}
    (hN : n + 1 = M * p + w) (g g' : (PowerSeries CohField)ˣ)
    (hg : ∀ i ≤ w, (paddedWholeCoframeCap P h).coefficients i = (PowerSeries.coeff i) g)
    (hh : ∀ i ≤ w, (paddedWholeCoframeCap P.rotate ((profile_rotate_top P).trans h)).coefficients i
      = (PowerSeries.coeff i) g')
    (hA : M * p + (w + 1) ≤ n + 1 + 1) (hB : 0 + (w + 1) ≤ n + 1 + 1) (hB0 : 0 + (w + 1) ≤ n + 1)
    (al : ordinarySeatCut (paddedWholeCoframeCap P h).negativeInverse (M * p))
    (br : ordinarySeatCut
      (paddedWholeCoframeCap P.rotate ((profile_rotate_top P).trans h)).negativeInverse
      (0 + (w + 1))) :
    ordinaryCapFrameTurn g' g
        ((paddedWholeCoframeCap P h).normalized.submatrix (strideWindow hA) (strideWindow hA)) =
      (wholePhysicalCoframeCap P.rotate ((profile_rotate_top P).trans h)).normalized.submatrix
        (strideWindow hB0) (strideWindow hB0) := by
  have hab : M * p + 0 + w = n + 1 := by omega
  have ar : ordinarySeatCut (paddedWholeCoframeCap P h).negativeInverse (M * p + (w + 1)) := by
    intro i j hi hj
    have := j.isLt
    omega
  have bl : ordinarySeatCut
      (paddedWholeCoframeCap P.rotate ((profile_rotate_top P).trans h)).negativeInverse 0 := by
    intro i j hi
    omega
  have key := padded_whole_window_duality P h hA hB hab g g' hg hh al ar bl br
  rw [key]
  exact padded_window_eq_unpadded _ _ hB hB0

end Padded

end SkewRestorationBash
