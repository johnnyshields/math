-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/FirstGradeAtlas.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/FirstGradeAtlas.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/FirstGradeAtlas.lean (dependency closure of the cell admission)
import SkewCoframeRigidity.Coframe.Atlas
import SkewCoframeRigidity.Coframe.Coprime
import SkewCoframeRigidity.Unshifted.Components

/-!
# The boundary of a zero-free core and the coframe atlas

Formalizes `shields-2026-skew-ribbon-recognition.tex`, the coframe steps in the proof of
`ph:first-grade`: the boundary entries of the adjugate of a connected diagram are its corner times
the coefficients of its right and left coframes, and agreement of both coframes through
`⌊M / 2⌋` recovers the diagram.

`keyAdj D j k` is the adjugate entry of the coherent Jacobi-Trudi matrix of `D` over
`ℚ[ϑ, H₁, H₂, …]` at the row beta `j` and the column beta `k`, zero at an absent beta.  For a
normalized connected `D` of span `M`:

* `keyAdj_top`: `𝒜(M, i) = κ G_i` (Cramer's rule on the rows below the top);
* `keyAdj_rotation`: the left boundary `𝒜(M - l, 0)` is the right boundary of the half-turn;
* `keyAdj_numerator`: `∑_c 𝒜(M, c) H_{z - c} = κ [H G]_z` for `z < M`, which is nonzero exactly at
  a position `0 < z < M` that is not a row beta (the numerator-zero assertion of the atlas);
* `range_eq_of_coframe_window`: if the right coframes and the coframes of the half-turns agree
  through `⌊M / 2⌋`, the two diagrams have the same row and column betas.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial Finset Matrix

/-- The keyed adjugate of the coherent Jacobi-Trudi matrix at the row beta `j` and the column
beta `k`, zero at an absent beta. -/
noncomputable def keyAdj {N : ℕ} (D : BetaDiagram N) (j k : ℤ) : CohRing :=
  ∑ c, ∑ r, if D.col c = k ∧ D.row r = j then
    adjugate (fullMatrixOf (MvPolynomial.X : ℕ → CohRing) D) c r else 0

section Keyed

variable {N : ℕ} (D : BetaDiagram N)

theorem keyAdj_apply (c r : Fin N) :
    keyAdj D (D.row r) (D.col c) =
      adjugate (fullMatrixOf (MvPolynomial.X : ℕ → CohRing) D) c r := by
  classical
  unfold keyAdj
  rw [Finset.sum_eq_single c, Finset.sum_eq_single r]
  · simp
  · intro r' _ hr; rw [if_neg]; rintro ⟨-, h⟩; exact hr (D.row_strictAnti.injective h)
  · simp
  · intro c' _ hc
    refine Finset.sum_eq_zero fun r' _ => ?_
    rw [if_neg]; rintro ⟨h, -⟩; exact hc (D.col_strictAnti.injective h)
  · simp

theorem keyAdj_of_row {j : ℤ} (hj : ∀ r, D.row r ≠ j) (k : ℤ) : keyAdj D j k = 0 :=
  Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun r _ => by
    rw [if_neg]; rintro ⟨-, h⟩; exact hj r h

theorem keyAdj_of_col (j : ℤ) {k : ℤ} (hk : ∀ c, D.col c ≠ k) : keyAdj D j k = 0 :=
  Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun r _ => by
    rw [if_neg]; rintro ⟨h, -⟩; exact hk c h

/-- The keyed adjugate at a fixed row beta, as a sum over the columns. -/
theorem keyAdj_row (r : Fin N) (k : ℤ) :
    keyAdj D (D.row r) k = ∑ c, if D.col c = k then
      adjugate (fullMatrixOf (MvPolynomial.X : ℕ → CohRing) D) c r else 0 := by
  classical
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single r]
  · by_cases h : D.col c = k <;> simp [h]
  · intro r' _ hr; rw [if_neg]; rintro ⟨-, h⟩; exact hr (D.row_strictAnti.injective h)
  · simp

/-- The keyed adjugate at a fixed column beta, as a sum over the rows. -/
theorem keyAdj_col (c : Fin N) (j : ℤ) :
    keyAdj D j (D.col c) = ∑ r, if D.row r = j then
      adjugate (fullMatrixOf (MvPolynomial.X : ℕ → CohRing) D) c r else 0 := by
  classical
  unfold keyAdj
  rw [Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : D.row r = j <;> simp [h]
  · intro c' _ hc
    refine Finset.sum_eq_zero fun r' _ => ?_
    rw [if_neg]; rintro ⟨h, -⟩; exact hc (D.col_strictAnti.injective h)
  · simp

end Keyed

/-! ### Cramer's rule on the rows below the top -/

section Cramer

variable {n : ℕ} (D : BetaDiagram (n + 1))

local notation "F" => fullMatrixOf (MvPolynomial.X : ℕ → CohRing) D
local notation "ι" => algebraMap CohRing CohField

/-- The column of the adjugate at the top row, scaled by the corner, is the coframe. -/
theorem adjugate_castSucc_top (hD : D.Connected) (j : Fin n) :
    ι (adjugate F j.castSucc 0) = ι (adjugate F (Fin.last n) 0) * coframeVec D j := by
  set w : Fin n → CohField := fun c => ι (adjugate F c.castSucc 0) with hw
  set T := properMatrixOf cohLetters D with hT
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.mpr (properDet_cohLetters_ne_zero hD)
  have hrow : ∀ i : Fin n,
      (T *ᵥ w) i = -(ι (adjugate F (Fin.last n) 0) * topVecOf cohLetters D i) := by
    intro i
    have h := congrFun (congrFun (mul_adjugate F) i.succ) 0
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at h
    simp only [Matrix.smul_apply, Matrix.one_apply, Fin.succ_ne_zero, if_false, smul_zero] at h
    have h' := congrArg ι h
    simp only [map_add, map_sum, map_mul, map_zero] at h'
    rw [Matrix.mulVec, dotProduct]
    have e1 : ∀ j : Fin n, T i j = ι (F i.succ j.castSucc) := fun j => by
      rw [hT, properMatrix_cohLetters]; rfl
    have e2 : topVecOf cohLetters D i = ι (F i.succ (Fin.last n)) := by
      unfold topVecOf fullMatrixOf
      simp only [Matrix.of_apply]
      unfold letterOf cohLetters
      split_ifs <;> simp
    simp only [e1, e2, hw]
    linear_combination h'
  have hcv : coframeVec D = -(T⁻¹ *ᵥ topVecOf cohLetters D) := rfl
  set κ : CohField := ι (adjugate F (Fin.last n) 0) with hκ
  have key : w = κ • coframeVec D := by
    have h1 : T *ᵥ w = -(κ • topVecOf cohLetters D) := by
      funext i; rw [hrow i]; simp [smul_eq_mul]
    calc w = T⁻¹ *ᵥ (T *ᵥ w) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hTu, Matrix.one_mulVec]
      _ = _ := by
            rw [h1, hcv, Matrix.mulVec_neg, Matrix.mulVec_smul, smul_neg]
  exact congrFun key j

theorem adjugate_last_top :
    adjugate F (Fin.last n) 0 = cohCorner D := by
  rw [adjugate_fin_succ_eq_det_submatrix]
  simp only [cohCorner, cornerOf, Fin.val_zero, Fin.val_last, zero_add]
  congr 1
  congr 1
  ext i j
  simp [fullMatrixOf, properMatrixOf, Fin.succAbove_zero, Fin.succAbove_last]

variable (hn : D.col (Fin.last n) = 0)
include hn

theorem keyAdj_top_zero : keyAdj D (D.row 0) 0 = cohCorner D := by
  rw [← hn, keyAdj_apply, adjugate_last_top]

/-- **The right boundary is the corner times the right coframe.** -/
theorem keyAdj_top (hD : D.Connected) (i : ℕ) :
    ι (keyAdj D (D.row 0) i) = ι (keyAdj D (D.row 0) 0) * (coframe D).coeff i := by
  rw [keyAdj_top_zero D hn]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [show ((0 : ℕ) : ℤ) = 0 from rfl, keyAdj_top_zero D hn, coframe_coeff_zero, mul_one]
  by_cases hs : i ∈ colSet D
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hs
    rw [← col_castSucc_eq D hn j, keyAdj_apply, coframe_coeff_colPos,
      adjugate_castSucc_top D hD j, adjugate_last_top]
  · rw [keyAdj_of_col D _ (k := (i : ℤ)), map_zero]
    · rw [show coframe D = uniPoly (coframeVec D) (colPos D) from rfl,
        uniPoly_coeff_of_ne _ _ _ hi, mul_zero]
      intro j hj; exact hs (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    · intro c hc
      cases c using Fin.lastCases with
      | last => rw [hn] at hc; omega
      | cast j =>
        rw [col_castSucc_eq D hn j] at hc
        exact hs (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by exact_mod_cast hc⟩)

/-- **The numerator coefficients.**  `∑_c 𝒜(M, c) H_{z - c} = κ [H G]_z` for `z < M`. -/
theorem keyAdj_numerator (hD : D.Connected) {z : ℕ} (hz : z < span D) :
    ι (∑ c, adjugate F c 0 * letterOf (MvPolynomial.X : ℕ → CohRing) ((z : ℤ) - D.col c)) =
      ι (keyAdj D (D.row 0) 0) * (numerator D).coeff z := by
  have hnum : (numerator D).coeff z =
      ∑ b ∈ range (z + 1), cohLetters (z - b) * (coframe D).coeff b := by
    rw [show numerator D = numeratorOf cohLetters D from rfl, numeratorOf_coeff, if_pos hz,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (seriesOf cohLetters) *
          PowerSeries.coeff b ((coframeOf cohLetters D : PowerSeries CohField)))]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    simp only [seriesOf, PowerSeries.coeff_mk, Polynomial.coeff_coe]
    rw [show z + 1 - 1 - b = z - b by omega, show z - (z - b) = b by omega]
    rfl
  rw [hnum, Finset.mul_sum]
  have hterm : ∀ b ∈ range (z + 1), ι (keyAdj D (D.row 0) 0) *
      (cohLetters (z - b) * (coframe D).coeff b) =
        ι (∑ c, if D.col c = b then adjugate F c 0 * MvPolynomial.X (z - b) else 0) := by
    intro b _
    rw [mul_left_comm, ← keyAdj_top D hn hD b, keyAdj_row,
      show cohLetters (z - b) = ι (MvPolynomial.X (z - b)) from rfl, ← map_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp [mul_comm]
  rw [Finset.sum_congr rfl hterm, ← map_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc0 : 0 ≤ D.col c := by
    rw [← hn]; exact D.col_strictAnti.antitone (Fin.le_last c)
  by_cases hcz : D.col c ≤ z
  · obtain ⟨b, hb⟩ : ∃ b : ℕ, D.col c = b := ⟨(D.col c).toNat, by omega⟩
    rw [Finset.sum_eq_single b]
    · rw [if_pos hb, hb, letterOf, if_neg (by omega)]
      congr 2
      omega
    · intro b' _ hb'; rw [if_neg]; intro h; exact hb' (by omega)
    · intro hb'; exfalso; apply hb'; rw [mem_range]; omega
  · rw [letterOf, if_pos (by omega), mul_zero]
    symm
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [mem_range] at hb
    rw [if_neg (by omega)]

end Cramer

/-! ### The half-turn -/

section Rotation

variable {n : ℕ} (D : BetaDiagram (n + 1))

theorem adjugate_rotation (c r : Fin (n + 1)) :
    adjugate (fullMatrixOf (MvPolynomial.X : ℕ → CohRing) D.rotation) c r =
      adjugate (fullMatrixOf (MvPolynomial.X : ℕ → CohRing) D) r.rev c.rev := by
  rw [fullMatrixOf_rotation]
  have h := congrFun (congrFun (adjugate_submatrix_equiv_self (Fin.revPerm (n := n + 1))
    ((fullMatrixOf (MvPolynomial.X : ℕ → CohRing) D)ᵀ)) c) r
  change adjugate (((fullMatrixOf (MvPolynomial.X : ℕ → CohRing) D)ᵀ).submatrix
    (Fin.revPerm (n := n + 1)) (Fin.revPerm (n := n + 1))) c r = _
  rw [h, Matrix.submatrix_apply, ← Matrix.transpose_apply (adjugate _), ← adjugate_transpose,
    Matrix.transpose_transpose]
  rfl

/-- The keyed adjugate of the half-turn. -/
theorem keyAdj_rotation (j k : ℤ) :
    keyAdj D.rotation j k = keyAdj D (D.largestLabel - k) (D.largestLabel - j) := by
  unfold keyAdj
  simp only [adjugate_rotation, BetaDiagram.rotation_row, BetaDiagram.rotation_col]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Fin.revPerm (n := n + 1)) _ _ fun r => ?_
  refine Fintype.sum_equiv (Fin.revPerm (n := n + 1)) _ _ fun c => ?_
  simp only [Fin.revPerm_apply]
  congr 1
  apply propext
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

end Rotation

/-! ### Recovery from the two half-windows -/

section Window

variable {n : ℕ} (D : BetaDiagram (n + 1))

theorem mem_range_col_iff_colSet (hn : D.col (Fin.last n) = 0) {y : ℤ} (hy : 0 < y) :
    y ∈ Set.range D.col ↔ y.toNat ∈ colSet D := by
  rw [mem_range_col D hn]
  constructor
  · rintro (h | ⟨s, hs, rfl⟩)
    · omega
    · simpa using hs
  · intro h; exact Or.inr ⟨_, h, by omega⟩

theorem mem_range_row_iff_rowSet (hn : D.col (Fin.last n) = 0) {y : ℤ} (hy : y < span D) :
    y ∈ Set.range D.row ↔ 0 < y ∧ y.toNat ∈ rowSet D := by
  rw [mem_range_row D hn]
  constructor
  · rintro (h | ⟨s, hs, rfl⟩)
    · omega
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨by exact_mod_cast rowPos_pos D j, by simpa using hs⟩
  · rintro ⟨h0, h⟩; exact Or.inr ⟨_, h, by omega⟩

theorem range_rotation_row (y : ℤ) :
    y ∈ Set.range D.rotation.row ↔ D.largestLabel - y ∈ Set.range D.col := by
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i.rev, by simp⟩
  · rintro ⟨i, hi⟩; exact ⟨i.rev, by simp [Fin.rev_rev, hi]⟩

theorem range_rotation_col (y : ℤ) :
    y ∈ Set.range D.rotation.col ↔ D.largestLabel - y ∈ Set.range D.row := by
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i.rev, by simp⟩
  · rintro ⟨i, hi⟩; exact ⟨i.rev, by simp [Fin.rev_rev, hi]⟩

theorem col_nonneg (hn : D.col (Fin.last n) = 0) (c : Fin (n + 1)) : 0 ≤ D.col c := by
  rw [← hn]; exact D.col_strictAnti.antitone (Fin.le_last c)

theorem col_lt_span (hn : D.col (Fin.last n) = 0) (c : Fin (n + 1)) : D.col c < span D := by
  have h1 := D.row_nonempty c
  have h2 : D.row c ≤ D.row 0 := D.row_strictAnti.antitone (Fin.zero_le c)
  have := row_zero_eq D hn
  omega

theorem row_pos (hn : D.col (Fin.last n) = 0) (r : Fin (n + 1)) : 0 < D.row r := by
  have := D.row_nonempty r
  have := col_nonneg D hn r
  omega

theorem row_le_span (hn : D.col (Fin.last n) = 0) (r : Fin (n + 1)) : D.row r ≤ span D := by
  have h2 : D.row r ≤ D.row 0 := D.row_strictAnti.antitone (Fin.zero_le r)
  have := row_zero_eq D hn
  omega

end Window

/-- Coefficients of the numerator through `t ≤ M` depend only on the coframe through `t`. -/
theorem numerator_coeff_congr {n m : ℕ} {D : BetaDiagram (n + 1)} {E : BetaDiagram (m + 1)}
    (hs : span D = span E) {t : ℕ} (hG : ∀ i ≤ t, (coframe D).coeff i = (coframe E).coeff i)
    {i : ℕ} (hi : i ≤ t) : (numerator D).coeff i = (numerator E).coeff i := by
  rw [show numerator D = numeratorOf cohLetters D from rfl,
    show numerator E = numeratorOf cohLetters E from rfl, numeratorOf_coeff, numeratorOf_coeff, hs]
  split_ifs
  · rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [Polynomial.coeff_coe]
    rw [show (coframeOf cohLetters D) = coframe D from rfl,
      show (coframeOf cohLetters E) = coframe E from rfl, hG p.2 (by omega)]
  · rfl

/-- **Recovery from the two half-windows.**  Two normalized connected diagrams of the same span
`M` whose right coframes agree through `⌊M / 2⌋`, and whose half-turns' right coframes (their left
coframes) agree through `⌊M / 2⌋`, have the same row betas and the same column betas. -/
theorem range_eq_of_coframe_window {n m : ℕ} {D : BetaDiagram (n + 1)} {E : BetaDiagram (m + 1)}
    (hDn : D.col (Fin.last n) = 0) (hEn : E.col (Fin.last m) = 0)
    (hD : D.Connected) (hE : E.Connected) (hs : span D = span E)
    (hR : ∀ i ≤ span D / 2, (coframe D).coeff i = (coframe E).coeff i)
    (hL : ∀ i ≤ span D / 2, (coframe D.rotation).coeff i = (coframe E.rotation).coeff i) :
    Set.range D.row = Set.range E.row ∧ Set.range D.col = Set.range E.col := by
  set M := span D with hMdef
  have hDr := hD.rotation
  have hEr := hE.rotation
  have hDrn := BetaDiagram.rotation_col_last D hDn
  have hErn := BetaDiagram.rotation_col_last E hEn
  have hLD : D.largestLabel = (M : ℤ) := (span_cast D).symm
  have hLE : E.largestLabel = (M : ℤ) := by
    have := span_cast E; rw [← hs] at this; exact this.symm
  have hsr : span D.rotation = span E.rotation := by simp only [span_rotation]; exact hs
  have hMr : span D.rotation = M := by simp [span_rotation, hMdef]
  -- the windows on the column sets
  have hcolR : ∀ s : ℕ, 0 < s → s ≤ M / 2 → (s ∈ colSet D ↔ s ∈ colSet E) := by
    intro s hs0 hsM
    rw [← coframe_coeff_ne_zero_iff hD hs0, ← coframe_coeff_ne_zero_iff hE hs0, hR s hsM]
  have hcolL : ∀ s : ℕ, 0 < s → s ≤ M / 2 → (s ∈ colSet D.rotation ↔ s ∈ colSet E.rotation) := by
    intro s hs0 hsM
    rw [← coframe_coeff_ne_zero_iff hDr hs0, ← coframe_coeff_ne_zero_iff hEr hs0, hL s hsM]
  have hrowR : ∀ i : ℕ, 0 < i → i ≤ M / 2 → (i ∈ rowSet D ↔ i ∈ rowSet E) := by
    intro i hi0 hiM
    have hlt : i < M := by omega
    rw [← numerator_coeff_eq_zero_iff hD hi0 hlt,
      ← numerator_coeff_eq_zero_iff hE hi0 (by rw [← hs]; exact hlt),
      numerator_coeff_congr hs hR hiM]
  have hrowL : ∀ i : ℕ, 0 < i → i ≤ M / 2 → (i ∈ rowSet D.rotation ↔ i ∈ rowSet E.rotation) := by
    intro i hi0 hiM
    have hlt : i < span D.rotation := by rw [hMr]; omega
    rw [← numerator_coeff_eq_zero_iff hDr hi0 hlt,
      ← numerator_coeff_eq_zero_iff hEr hi0 (by rw [← hsr]; exact hlt),
      numerator_coeff_congr hsr hL hiM]
  have hMpos : 0 < M := span_pos D
  constructor
  · ext y
    by_cases hyM : y < M
    · by_cases hy0 : 0 < y
      · by_cases hyw : y ≤ M / 2
        · rw [mem_range_row_iff_rowSet D hDn hyM,
            mem_range_row_iff_rowSet E hEn (by rw [← hs]; exact hyM)]
          have := hrowR y.toNat (by omega) (by omega)
          tauto
        · -- `M - y` is a column of the half-turn in the window
          have h1 : y ∈ Set.range D.row ↔ (M - y : ℤ).toNat ∈ colSet D.rotation := by
            rw [← mem_range_col_iff_colSet D.rotation hDrn (by omega), range_rotation_col,
              hLD, show M - (M - y) = y by ring]
          have h2 : y ∈ Set.range E.row ↔ (M - y : ℤ).toNat ∈ colSet E.rotation := by
            rw [← mem_range_col_iff_colSet E.rotation hErn (by omega), range_rotation_col,
              hLE, show M - (M - y) = y by ring]
          rw [h1, h2]
          exact hcolL _ (by omega) (by omega)
      · constructor <;> rintro ⟨r, rfl⟩
        · exact absurd (row_pos D hDn r) hy0
        · exact absurd (row_pos E hEn r) hy0
    · by_cases hyeq : y = M
      · subst hyeq
        exact ⟨fun _ => ⟨0, by rw [row_zero_eq E hEn, ← hs]⟩,
          fun _ => ⟨0, row_zero_eq D hDn⟩⟩
      · constructor <;> rintro ⟨r, rfl⟩
        · have := row_le_span D hDn r; omega
        · have := row_le_span E hEn r; rw [← hs] at this; omega
  · ext y
    by_cases hy0 : 0 < y
    · by_cases hyM : y < M
      · by_cases hyw : y ≤ M / 2
        · rw [mem_range_col_iff_colSet D hDn hy0, mem_range_col_iff_colSet E hEn hy0]
          exact hcolR _ (by omega) (by omega)
        · have h1 : y ∈ Set.range D.col ↔
              0 < M - y ∧ (M - y : ℤ).toNat ∈ rowSet D.rotation := by
            rw [← mem_range_row_iff_rowSet D.rotation hDrn (by rw [hMr]; omega),
              range_rotation_row, hLD, show M - (M - y) = y by ring]
          have h2 : y ∈ Set.range E.col ↔
              0 < M - y ∧ (M - y : ℤ).toNat ∈ rowSet E.rotation := by
            rw [← mem_range_row_iff_rowSet E.rotation hErn
              (by rw [span_rotation, ← hs]; omega), range_rotation_row, hLE,
              show M - (M - y) = y by ring]
          rw [h1, h2]
          have := hrowL (M - y : ℤ).toNat (by omega) (by omega)
          tauto
      · constructor <;> rintro ⟨r, rfl⟩
        · have := col_lt_span D hDn r; omega
        · have := col_lt_span E hEn r; rw [← hs] at this; omega
    · by_cases hyz : y = 0
      · subst hyz; exact ⟨fun _ => ⟨Fin.last m, hEn⟩, fun _ => ⟨Fin.last n, hDn⟩⟩
      · constructor <;> rintro ⟨r, rfl⟩
        · have := col_nonneg D hDn r; omega
        · have := col_nonneg E hEn r; omega

end SkewRibbonRecognition.Endpoints
