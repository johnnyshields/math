/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowCreation
import SkewRestorationBash.Exit.CellsBoardTurn

/-!
# The creation column of a cap board is the gauge column

A cap board whose rows are window rows of the whole proper board (not the omitted slot) and whose
columns contain the window columns other than position zero has the creation column of the whole
inverse as its own creation column: both are the unique vector with first entry one, supported on
the cap columns, killed by the retained rows.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- Uniqueness of a column vector with first entry one, supported on the retained columns and
position zero, and killed by the retained rows. -/
theorem cap_column_unique {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {H : Matrix ι ι K} (cap : OrdinaryGapBoard H) (z : ι) (hz : z ∉ cap.cols)
    (y y' : ι → K) (hy : y z = 1) (hy' : y' z = 1)
    (hs : ∀ a, a ∉ cap.cols → a ≠ z → y a = 0) (hs' : ∀ a, a ∉ cap.cols → a ≠ z → y' a = 0)
    (hr : ∀ i ∈ cap.rows, (H *ᵥ y) i = 0) (hr' : ∀ i ∈ cap.rows, (H *ᵥ y') i = 0) : y = y' := by
  let d : ι → K := y - y'
  let e : ι → K := Pi.single z 1
  have hd : ∀ i ∉ cap.cols, d i = 0 := by
    intro i hi
    by_cases hiz : i = z
    · subst hiz; simp [d, hy, hy']
    · simp [d, hs i hi hiz, hs' i hi hiz]
  have hX : ∀ i ∉ cap.cols, ∀ j, (Matrix.vecMulVec d e) i j = 0 := by
    intro i hi j
    simp [Matrix.vecMulVec_apply, hd i hi]
  have h0 : ∀ i ∉ cap.cols, ∀ j, (0 : Matrix ι ι K) i j = 0 := fun _ _ _ => rfl
  have hX0 := cap.solve_unique (Matrix.vecMulVec d e) 0 hX h0 (by
    intro i hi j
    rw [Matrix.mul_vecMulVec, Matrix.mul_zero]
    have : (H *ᵥ d) i = 0 := by
      simp only [d, Matrix.mulVec_sub, Pi.sub_apply, hr i hi, hr' i hi, sub_self]
    simp [Matrix.vecMulVec_apply, this])
  funext i
  have := congrFun (congrFun hX0 i) z
  simp [Matrix.vecMulVec_apply, d, e] at this
  exact sub_eq_zero.mp this

/-- The first `w + 1` creation coefficients of the whole inverse satisfy the conditions of a cap
column: first entry one, supported on the cap columns and position zero, killed by every retained
row. -/
theorem creation_prefix_conditions (D : Diagram) (hD : IsConnectedSkew D) {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {t₁ w a : ℕ} (h1 : 1 ≤ t₁)
    (ht₁ : t₁ + (w + 1) ≤ n + 1) (R C : Finset (Fin (w + 1)))
    (hR : ∀ x ∈ R, x.val ≠ a ∧
      strideWindow ht₁ x ∈ Set.range (wholeProperRows (cellProfile D).2 hN))
    (hC : ∀ x : Fin (w + 1), x.val ≠ 0 →
      strideWindow ht₁ x ∈ Set.range (wholeProperCols (cellProfile D).2 hN) → x ∈ C)
    (hX0 : ∀ x : ℕ, x < w + 1 →
      Xw D (x : ℤ) = Xw D ((t₁ + x : ℕ) : ℤ) - (if x = a then 1 else 0))
    (hY0 : ∀ x : ℕ, x < w + 1 → Yw D (x : ℤ) = Yw D ((t₁ + x : ℕ) : ℤ)) :
    let u : Fin (w + 1) → CohField := fun x => wholeCreationCoefficients (cellProfile D).2 hN x.val
    u 0 = 1 ∧ (∀ x, x ∉ C → x ≠ 0 → u x = 0) ∧
      ∀ i ∈ R, (physicalRawMatrix (w + 1) *ᵥ u) i = 0 := by
  intro u
  have hwn : w + 1 ≤ n + 1 := by omega
  set P := (cellProfile D).2 with hP
  let rows := wholeProperRows P hN
  let cols := wholeProperCols P hN
  let B := wholeProperInverse P
  obtain ⟨hAB, -⟩ := whole_proper_inverse_laws P hN
  let Wh := embeddedNegativeInverse rows cols B
  let H := physicalRawMatrix (n + 1)
  let e₀ : Fin (n + 1) → CohField := Pi.single 0 1
  let gf := creationColumn Wh H e₀
  have hg : wholeCreationCoefficients P hN = columnCoefficients gf := rfl
  have hgf : ∀ x : Fin (w + 1), wholeCreationCoefficients P hN x.val =
      gf ⟨x.val, by omega⟩ := by
    intro x
    rw [hg]
    simp [columnCoefficients, show x.val < n + 1 by omega]
  have hg0 : wholeCreationCoefficients P hN 0 = 1 :=
    embedded_creation_coefficient_zero rows cols B (whole_proper_cols_ne_zero P hN)
  refine ⟨by simpa [u] using hg0, ?_, ?_⟩
  · intro x hx hx0
    have hx1 : ¬ Yw D ((t₁ + x.val : ℕ) : ℤ) = 1 := by
      intro hy
      exact hx (hC x (fun h => hx0 (Fin.ext (by simpa using h)))
        ((proper_col_mem_iff_Yw D hD hN (p := t₁ + x.val) (by omega)
          (by omega) (by omega)).mpr hy))
    have hx2 : ¬ Yw D (x.val : ℤ) = 1 := by rwa [hY0 x.val x.isLt]
    have hnc : (⟨x.val, by omega⟩ : Fin (n + 1)) ∉ Set.range cols := fun hm =>
      hx2 ((proper_col_mem_iff_Yw D hD hN (p := x.val) (by
        have : x.val ≠ 0 := fun h => hx0 (Fin.ext (by simpa using h))
        omega) (by omega) (by omega)).mp hm)
    show wholeCreationCoefficients P hN x.val = 0
    rw [hgf x]
    simp only [gf, creationColumn, Pi.add_apply]
    have : (Wh *ᵥ (H *ᵥ e₀)) ⟨x.val, by omega⟩ = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun b _ => by
        have := embed_apply_not_col rows cols B hnc b
        simp only [Wh]
        rw [this, zero_mul]
    rw [this]
    simp only [e₀, Pi.single_apply]
    rw [if_neg (fun h => hx0 (Fin.ext (by simpa using congrArg Fin.val h)))]
    simp
  · intro i hi
    obtain ⟨hri, hrx⟩ := hR i hi
    have hXr : Xw D ((t₁ + i.val : ℕ) : ℤ) = 1 :=
      (proper_row_mem_iff_Xw D hD hN (p := t₁ + i.val) (by omega) (by omega) (by omega)).mp hrx
    have hX1 : Xw D (i.val : ℤ) = 1 := by
      rw [hX0 _ i.isLt, hXr, if_neg hri]; simp
    have hpos : 1 ≤ i.val := by
      by_contra h0
      have : i.val = 0 := by omega
      rw [this, Nat.cast_zero, Xw_zero] at hX1
      omega
    have hmem := (proper_row_mem_iff_Xw D hD hN (p := i.val) hpos (by omega)
      (by omega)).mpr hX1
    obtain ⟨iw, hiw⟩ := hmem
    have hz := congrFun (creation_column_on_retained_rows rows cols H B e₀ hAB) iw
    simp only [Function.comp_apply, Pi.zero_apply] at hz
    have hiw' : rows iw = ⟨i.val, by omega⟩ := hiw
    rw [hiw'] at hz
    set x := i.val with hxdef
    let g := wholeCreationCoefficients P hN
    let f : ℕ → CohField := fun j => if j ≤ x then physicalLetters (x - j) * g j else 0
    have hsum : ∀ m, x < m → ∑ j : Fin m, f j.val = ∑ j ∈ Finset.range (x + 1), f j := by
      intro m hm
      rw [Fin.sum_univ_eq_sum_range f m]
      symm
      apply Finset.sum_subset (Finset.range_mono (show x + 1 ≤ m by omega))
      intro j _ hj
      simp only [f]
      rw [if_neg (by simpa [Nat.lt_succ_iff] using hj)]
    have gfun : ∀ j : Fin (n + 1), g j.val = gf j := by
      intro j
      simp [g, hg, columnCoefficients, j.isLt]
    have e1 : (physicalRawMatrix (w + 1) *ᵥ fun y : Fin (w + 1) => g y.val) i =
        ∑ j : Fin (w + 1), f j.val := by
      simp only [Matrix.mulVec, dotProduct, physicalRawMatrix, Shields.toeplitzLower_apply, f]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [hxdef]
    have e2 : (H *ᵥ gf) ⟨x, by omega⟩ = ∑ j : Fin (n + 1), f j.val := by
      simp only [Matrix.mulVec, dotProduct, H, physicalRawMatrix, Shields.toeplitzLower_apply, f]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [gfun j]
      split_ifs <;> simp [hxdef]
    show (physicalRawMatrix (w + 1) *ᵥ fun y : Fin (w + 1) => g y.val) i = 0
    rw [e1, hsum (w + 1) i.isLt, ← hsum (n + 1) (by omega), ← e2]
    exact hz

/-- The gauge column of a cap whose gauge agrees with the whole creation coefficients on `[0, w]`
is the creation column of the cap board. -/
theorem cap_gauge_creation (D : Diagram) (hD : IsConnectedSkew D) {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {t₁ w a : ℕ} (h1 : 1 ≤ t₁)
    (ht₁ : t₁ + (w + 1) ≤ n + 1)
    (cap : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (h0 : (0 : Fin (w + 1)) ∉ cap.cols)
    (hR : ∀ x ∈ cap.rows, x.val ≠ a ∧
      strideWindow ht₁ x ∈ Set.range (wholeProperRows (cellProfile D).2 hN))
    (hC : ∀ x : Fin (w + 1), x.val ≠ 0 →
      strideWindow ht₁ x ∈ Set.range (wholeProperCols (cellProfile D).2 hN) → x ∈ cap.cols)
    (hX0 : ∀ x : ℕ, x < w + 1 →
      Xw D (x : ℤ) = Xw D ((t₁ + x : ℕ) : ℤ) - (if x = a then 1 else 0))
    (hY0 : ∀ x : ℕ, x < w + 1 → Yw D (x : ℤ) = Yw D ((t₁ + x : ℕ) : ℤ))
    (g : (PowerSeries CohField)ˣ)
    (hg : ∀ k ≤ w, PowerSeries.coeff k (g : PowerSeries CohField) =
      wholeCreationCoefficients (cellProfile D).2 hN k) :
    (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1 =
      creationColumn cap.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1) := by
  obtain ⟨u0, us, ur⟩ := creation_prefix_conditions D hD hN h1 ht₁ cap.rows cap.cols hR hC hX0 hY0
  have hL : (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1 =
      fun x : Fin (w + 1) => wholeCreationCoefficients (cellProfile D).2 hN x.val := by
    change Shields.toeplitzLower (fun n => PowerSeries.coeff n (g : PowerSeries CohField)) (w + 1)
      *ᵥ Pi.single 0 1 = _
    rw [toeplitz_lower_mulVec_first]
    funext x
    exact hg x.val (Nat.le_of_lt_succ x.isLt)
  rw [hL]
  have hcr : (physicalRawMatrix (w + 1) *ᵥ creationColumn cap.physicalInverse
      (physicalRawMatrix (w + 1)) (Pi.single 0 1)) ∘ (Function.Embedding.subtype (· ∈ cap.rows))
      = 0 := creation_column_on_retained_rows (Function.Embedding.subtype (· ∈ cap.rows))
        (Function.Embedding.subtype (· ∈ cap.cols)) (physicalRawMatrix (w + 1)) cap.inverse
        (Pi.single 0 1) cap.raw_mul_inverse
  refine cap_column_unique cap 0 h0 _ _ u0 ?_ us ?_ ur ?_
  · simp only [creationColumn, Pi.add_apply, Matrix.mulVec, dotProduct,
      cap.output_absent h0, zero_mul, Finset.sum_const_zero]
    simp
  · intro a ha ha0
    simp only [creationColumn, Pi.add_apply, Matrix.mulVec, dotProduct,
      cap.output_absent ha, zero_mul, Finset.sum_const_zero, Pi.single_apply, ha0, if_false]
    simp
  · intro i hi
    exact congrFun hcr ⟨i, hi⟩

/-- The first `w + 1` creation coefficients of the whole inverse satisfy the conditions of a cap
column: first entry one, supported on the cap columns and position zero, killed by every retained
row. -/
theorem creation_prefix_conditions_whole (D : Diagram) {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {w : ℕ} (hwn : w + 1 ≤ n + 1) (R C : Finset (Fin (w + 1)))
    (hR : ∀ x ∈ R, ∃ iw, ((wholeProperRows (cellProfile D).2 hN) iw).val = x.val)
    (hC : ∀ x : Fin (w + 1), x.val ≠ 0 →
      (∃ iw, ((wholeProperCols (cellProfile D).2 hN) iw).val = x.val) → x ∈ C) :
    let u : Fin (w + 1) → CohField := fun x => wholeCreationCoefficients (cellProfile D).2 hN x.val
    u 0 = 1 ∧ (∀ x, x ∉ C → x ≠ 0 → u x = 0) ∧
      ∀ i ∈ R, (physicalRawMatrix (w + 1) *ᵥ u) i = 0 := by
  intro u
  set P := (cellProfile D).2 with hP
  let rows := wholeProperRows P hN
  let cols := wholeProperCols P hN
  let B := wholeProperInverse P
  obtain ⟨hAB, -⟩ := whole_proper_inverse_laws P hN
  let Wh := embeddedNegativeInverse rows cols B
  let H := physicalRawMatrix (n + 1)
  let e₀ : Fin (n + 1) → CohField := Pi.single 0 1
  let gf := creationColumn Wh H e₀
  have hg : wholeCreationCoefficients P hN = columnCoefficients gf := rfl
  have hgf : ∀ x : Fin (w + 1), wholeCreationCoefficients P hN x.val =
      gf ⟨x.val, by omega⟩ := by
    intro x
    rw [hg]
    simp [columnCoefficients, show x.val < n + 1 by omega]
  have hg0 : wholeCreationCoefficients P hN 0 = 1 :=
    embedded_creation_coefficient_zero rows cols B (whole_proper_cols_ne_zero P hN)
  refine ⟨by simpa [u] using hg0, ?_, ?_⟩
  · intro x hx hx0
    have hx0' : x.val ≠ 0 := fun h => hx0 (Fin.ext (by simpa using h))
    have hnc : (⟨x.val, by omega⟩ : Fin (n + 1)) ∉ Set.range cols := by
      rintro ⟨iw, hiw⟩
      exact hx (hC x hx0' ⟨iw, by rw [hiw]⟩)
    show wholeCreationCoefficients P hN x.val = 0
    rw [hgf x]
    simp only [gf, creationColumn, Pi.add_apply]
    have : (Wh *ᵥ (H *ᵥ e₀)) ⟨x.val, by omega⟩ = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun b _ => by
        have := embed_apply_not_col rows cols B hnc b
        simp only [Wh]
        rw [this, zero_mul]
    rw [this]
    simp only [e₀, Pi.single_apply]
    rw [if_neg (fun h => hx0' (by simpa using congrArg Fin.val h))]
    simp
  · intro i hi
    obtain ⟨iw, hiw⟩ := hR i hi
    have hz := congrFun (creation_column_on_retained_rows rows cols H B e₀ hAB) iw
    simp only [Function.comp_apply, Pi.zero_apply] at hz
    have hiw' : rows iw = ⟨i.val, by omega⟩ := Fin.ext hiw
    rw [hiw'] at hz
    set x := i.val with hxdef
    let g := wholeCreationCoefficients P hN
    let f : ℕ → CohField := fun j => if j ≤ x then physicalLetters (x - j) * g j else 0
    have hsum : ∀ m, x < m → ∑ j : Fin m, f j.val = ∑ j ∈ Finset.range (x + 1), f j := by
      intro m hm
      rw [Fin.sum_univ_eq_sum_range f m]
      symm
      apply Finset.sum_subset (Finset.range_mono (show x + 1 ≤ m by omega))
      intro j _ hj
      simp only [f]
      rw [if_neg (by simpa [Nat.lt_succ_iff] using hj)]
    have gfun : ∀ j : Fin (n + 1), g j.val = gf j := by
      intro j
      simp [g, hg, columnCoefficients, j.isLt]
    have e1 : (physicalRawMatrix (w + 1) *ᵥ fun y : Fin (w + 1) => g y.val) i =
        ∑ j : Fin (w + 1), f j.val := by
      simp only [Matrix.mulVec, dotProduct, physicalRawMatrix, Shields.toeplitzLower_apply, f]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [hxdef]
    have e2 : (H *ᵥ gf) ⟨x, by omega⟩ = ∑ j : Fin (n + 1), f j.val := by
      simp only [Matrix.mulVec, dotProduct, H, physicalRawMatrix, Shields.toeplitzLower_apply, f]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [gfun j]
      split_ifs <;> simp [hxdef]
    show (physicalRawMatrix (w + 1) *ᵥ fun y : Fin (w + 1) => g y.val) i = 0
    rw [e1, hsum (w + 1) i.isLt, ← hsum (n + 1) (by omega), ← e2]
    exact hz

/-- The gauge column of the pin-zero cap of a whole board is the creation column of the cap board. -/
theorem whole_cap_gauge_creation (D : Diagram) {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {w : ℕ} (hwn : w + 1 ≤ n + 1)
    (cap : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hR : ∀ x ∈ cap.rows, ∃ iw, ((wholeProperRows (cellProfile D).2 hN) iw).val = x.val)
    (hC : ∀ x : Fin (w + 1), x.val ≠ 0 →
      (∃ iw, ((wholeProperCols (cellProfile D).2 hN) iw).val = x.val) → x ∈ cap.cols)
    (h0 : (0 : Fin (w + 1)) ∉ cap.cols)
    (g : (PowerSeries CohField)ˣ)
    (hg : ∀ k ≤ w, PowerSeries.coeff k (g : PowerSeries CohField) =
      wholeCreationCoefficients (cellProfile D).2 hN k) :
    (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1 =
      creationColumn cap.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1) := by
  obtain ⟨u0, us, ur⟩ := creation_prefix_conditions_whole D hN hwn cap.rows cap.cols hR hC
  have hL : (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1 =
      fun x : Fin (w + 1) => wholeCreationCoefficients (cellProfile D).2 hN x.val := by
    change Shields.toeplitzLower (fun n => PowerSeries.coeff n (g : PowerSeries CohField)) (w + 1)
      *ᵥ Pi.single 0 1 = _
    rw [toeplitz_lower_mulVec_first]
    funext x
    exact hg x.val (Nat.le_of_lt_succ x.isLt)
  rw [hL]
  have hcr : (physicalRawMatrix (w + 1) *ᵥ creationColumn cap.physicalInverse
      (physicalRawMatrix (w + 1)) (Pi.single 0 1)) ∘ (Function.Embedding.subtype (· ∈ cap.rows))
      = 0 := creation_column_on_retained_rows (Function.Embedding.subtype (· ∈ cap.rows))
        (Function.Embedding.subtype (· ∈ cap.cols)) (physicalRawMatrix (w + 1)) cap.inverse
        (Pi.single 0 1) cap.raw_mul_inverse
  refine cap_column_unique cap 0 h0 _ _ u0 ?_ us ?_ ur ?_
  · simp only [creationColumn, Pi.add_apply, Matrix.mulVec, dotProduct,
      cap.output_absent h0, zero_mul, Finset.sum_const_zero]
    simp
  · intro a ha ha0
    simp only [creationColumn, Pi.add_apply, Matrix.mulVec, dotProduct,
      cap.output_absent ha, zero_mul, Finset.sum_const_zero, Pi.single_apply, ha0, if_false]
    simp
  · intro i hi
    exact congrFun hcr ⟨i, hi⟩

end SkewRestorationBash
