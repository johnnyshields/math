/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryPinchRows
import SkewRestorationBash.CommonCut

/-!
# Live and nonspanning zero gaps from the actual cap equations

The literal cap omits one actual live row and the true initial column, whereas the candidate
zero deletes the same row and one column from the live head. All three solves use their complete
retained flags. A square cut or a lost endpoint makes the zero's extreme corner vanish.
The live-reference row replacement and the live-to-zero gap do not require an allocation of the
unchanged mate's zero heads (`subsec:asymmetric-bit-allocations-e13`, `rs:balanced-calibration`).
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

section PhysicalSolves

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
local notation "Mat" => Matrix ι ι K

private def gapFlag (S : Finset ι) : S ↪ ι := Function.Embedding.subtype _
private def gapSelect (S : Finset ι) : Matrix S ι K := (1 : Mat).submatrix (gapFlag S) id
private def gapInclude (S : Finset ι) : Matrix ι S K := (gapSelect (K := K) S).transpose

private theorem gap_select_mul {J : Type*} (S : Finset ι) (A : Matrix ι J K) :
    gapSelect (K := K) S * A = A.submatrix (gapFlag S) id := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.val]
  · simp [gapSelect, gapFlag, Matrix.one_apply]
  · intro k _ hk
    simp [gapSelect, gapFlag, Ne.symm hk]
  · simp

private theorem gap_mul_include {J : Type*} (S : Finset ι) (A : Matrix J ι K) :
    A * gapInclude (K := K) S = A.submatrix id (gapFlag S) := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j.val]
  · simp [gapInclude, gapSelect, gapFlag, Matrix.one_apply]
  · intro k _ hk
    simp [gapInclude, gapSelect, gapFlag, Ne.symm hk]
  · simp

/-- A genuine weak board on separate finite physical row and column flags; common flags
are retained in both lists. The two inverse equations concern only the actual square. -/
structure OrdinaryGapBoard (H : Mat) where
  rows : Finset ι
  cols : Finset ι
  inverse : Matrix cols rows K
  raw_mul_inverse : H.submatrix (gapFlag rows) (gapFlag cols) * inverse = 1
  inverse_mul_raw : inverse * H.submatrix (gapFlag rows) (gapFlag cols) = 1

/-- The complete negative inverse, extended by zero at every absent flag. -/
def OrdinaryGapBoard.physicalInverse {H : Mat} (B : OrdinaryGapBoard H) : Mat :=
  embeddedNegativeInverse (gapFlag B.rows) (gapFlag B.cols) B.inverse

omit [Fintype ι] in
private theorem gap_board_inverse_eq {H : Mat} (B : OrdinaryGapBoard H) :
    B.physicalInverse =
      -(gapInclude (K := K) B.cols * B.inverse * gapSelect (K := K) B.rows) := rfl

/-- The complete row equations on retained input flags, for every ambient right-hand side. -/
theorem OrdinaryGapBoard.row_equation {H : Mat} (B : OrdinaryGapBoard H)
    {i : ι} (hi : i ∈ B.rows) (j : ι) :
    (H * B.physicalInverse) i j = -(1 : Mat) i j := by
  have h : gapSelect (K := K) B.rows * (H * B.physicalInverse) = -gapSelect (K := K) B.rows := by
    rw [gap_board_inverse_eq, Matrix.mul_neg, Matrix.mul_neg]
    congr 1
    calc
      _ = ((gapSelect (K := K) B.rows * H * gapInclude (K := K) B.cols) * B.inverse) *
          gapSelect (K := K) B.rows := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [gap_select_mul, gap_mul_include, Matrix.submatrix_submatrix, Function.comp_id,
          Function.id_comp, B.raw_mul_inverse, Matrix.one_mul]
  rw [gap_select_mul] at h
  exact congrArg (fun (A : Matrix B.rows ι K) => A ⟨i, hi⟩ j) h

omit [Fintype ι] in
/-- Output padding is determined by actual column flags. -/
theorem OrdinaryGapBoard.output_absent {H : Mat} (B : OrdinaryGapBoard H)
    {i j : ι} (hi : i ∉ B.cols) : B.physicalInverse i j = 0 := by
  rw [gap_board_inverse_eq, Matrix.mul_assoc, Matrix.neg_apply, Matrix.mul_apply]
  have hz (c : B.cols) : (gapInclude B.cols : Matrix ι B.cols K) i c = 0 :=
    Matrix.one_apply_ne (fun h => by
      change (c : ι) = i at h
      exact hi (h ▸ c.property))
  simp only [hz, zero_mul, Finset.sum_const_zero, neg_zero]

omit [Fintype ι] in
/-- Input padding is determined independently by actual row flags. -/
theorem OrdinaryGapBoard.input_absent {H : Mat} (B : OrdinaryGapBoard H)
    {i j : ι} (hj : j ∉ B.rows) : B.physicalInverse i j = 0 := by
  rw [gap_board_inverse_eq, Matrix.neg_apply, Matrix.mul_apply]
  have hz (r : B.rows) : (gapSelect B.rows : Matrix B.rows ι K) r j = 0 :=
    Matrix.one_apply_ne (fun h => by
      change (r : ι) = j at h
      exact hj (h ▸ r.property))
  simp only [hz, mul_zero, Finset.sum_const_zero, neg_zero]

omit [Fintype ι] in
private theorem supported_matrix_eq_projection (S : Finset ι) (X : Mat)
    (hs : ∀ i ∉ S, ∀ j, X i j = 0) :
    X = gapInclude (K := K) S * X.submatrix (gapFlag S) id := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S
  · let ii : S := ⟨i, hi⟩
    rw [Finset.sum_eq_single ii]
    · change X i j = (1 : Mat) i i * X i j
      rw [Matrix.one_apply_eq, one_mul]
    · intro k _ hk
      have hz : (gapInclude S : Matrix ι S K) i k = 0 :=
        Matrix.one_apply_ne (fun h => hk (Subtype.ext h))
      rw [hz, zero_mul]
    · simp
  · have hz (k : S) : (gapInclude S : Matrix ι S K) i k = 0 :=
      Matrix.one_apply_ne (fun h => by
        change (k : ι) = i at h
        exact hi (h ▸ k.property))
    simp only [hz, zero_mul, Finset.sum_const_zero, hs i hi j]

/-- A complete inverse on the retained square makes its row equations injective on the
matrices supported on the retained output flags. -/
theorem OrdinaryGapBoard.solve_unique {H : Mat} (B : OrdinaryGapBoard H) (X Y : Mat)
    (hx : ∀ i ∉ B.cols, ∀ j, X i j = 0) (hy : ∀ i ∉ B.cols, ∀ j, Y i j = 0)
    (h : ∀ i ∈ B.rows, ∀ j, (H * X) i j = (H * Y) i j) : X = Y := by
  have he : (H * X).submatrix (gapFlag B.rows) id = (H * Y).submatrix (gapFlag B.rows) id := by
    apply Matrix.ext
    intro i j
    exact h i i.property j
  have hX := supported_matrix_eq_projection B.cols X hx
  have hY := supported_matrix_eq_projection B.cols Y hy
  have hfactor (A : Mat) (ha : A = gapInclude (K := K) B.cols * A.submatrix (gapFlag B.cols) id) :
      (H * A).submatrix (gapFlag B.rows) id =
        H.submatrix (gapFlag B.rows) (gapFlag B.cols) * A.submatrix (gapFlag B.cols) id := by
    calc
      (H * A).submatrix (gapFlag B.rows) id = gapSelect (K := K) B.rows * (H * A) :=
        (gap_select_mul _ _).symm
      _ = gapSelect (K := K) B.rows * (H * (gapInclude (K := K) B.cols *
          A.submatrix (gapFlag B.cols) id)) :=
        congrArg (fun M : Mat => gapSelect (K := K) B.rows * (H * M)) ha
      _ = _ := by
        simp only [← Matrix.mul_assoc, gap_select_mul, gap_mul_include,
          Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp]
  rw [hfactor X hX, hfactor Y hY] at he
  have hh := congrArg (fun M => B.inverse * M) he
  simp only [← Matrix.mul_assoc, B.inverse_mul_raw, Matrix.one_mul] at hh
  exact hX.trans ((congrArg (fun M => gapInclude (K := K) B.cols * M) hh).trans hY.symm)

/-- A cap that retains the proper columns and changes at most the terminal input row has
exactly the rank-one row-replacement correction. The row `e_wᵀ + H[w,:] P_pr` is the
physical terminal residual. If `w` is absent, the correction column is zero. -/
theorem ordinary_raw_row_replacement {H : Mat} (pr cap : OrdinaryGapBoard H)
    (hcols : pr.cols = cap.cols) (w : ι)
    (hrows : ∀ i ∈ cap.rows, i ≠ w → i ∈ pr.rows) :
    cap.physicalInverse = pr.physicalInverse + Matrix.vecMulVec
      (cap.physicalInverse.col w) (fun j => (1 : Mat) w j + (H * pr.physicalInverse) w j) := by
  let R : Mat := Matrix.vecMulVec (cap.physicalInverse.col w)
    (fun j => (1 : Mat) w j + (H * pr.physicalInverse) w j)
  apply cap.solve_unique _ (pr.physicalInverse + R)
  · intro i hi j
    exact cap.output_absent hi
  · intro i hi j
    have hi' : i ∉ pr.cols := hcols.symm ▸ hi
    simp [R, Matrix.vecMulVec_apply, Matrix.col_apply, cap.output_absent hi, pr.output_absent hi']
  · intro i hi j
    rw [cap.row_equation hi, Matrix.mul_add]
    simp only [Matrix.add_apply, R, Matrix.mul_vecMulVec, Matrix.vecMulVec_apply]
    have hw : (H *ᵥ cap.physicalInverse.col w) i = -(1 : Mat) i w :=
      cap.row_equation hi w
    rw [hw]
    by_cases he : i = w
    · subst i
      rw [Matrix.one_apply_eq]
      ring
    · rw [Matrix.one_apply_ne he, neg_zero, zero_mul, add_zero,
        pr.row_equation (hrows i hi he)]

/-- The physical live and zero candidates solve identical rows of the literal initial cap.
Since their only possible additional output is zero, their difference is the actual cap
creation column times its own first row. No chart or gap equality is a hypothesis. -/
theorem ordinary_raw_live_zero_gap {H : Mat}
    (cap live zero : OrdinaryGapBoard H) (o : ι) (hzero : o ∉ cap.cols)
    (hrowsL : cap.rows ⊆ live.rows) (hrowsZ : cap.rows ⊆ zero.rows)
    (hcolsL : live.cols ⊆ insert o cap.cols) (hcolsZ : zero.cols ⊆ insert o cap.cols) :
    let Δ := live.physicalInverse - zero.physicalInverse
    let g := creationColumn cap.physicalInverse H (Pi.single o 1)
    Δ = Matrix.vecMulVec g (Δ.row o) := by
  intro Δ g
  have hg (i : ι) (hi : i ∉ cap.cols) : g i = (Pi.single o 1 : ι → K) i := by
    simp only [g, creationColumn, Pi.add_apply, Matrix.mulVec, dotProduct]
    simp [cap.output_absent hi]
  have hg₀ : g o = 1 := by rw [hg o hzero, Pi.single_eq_same]
  have hsolve (i : ι) (hi : i ∈ cap.rows) : (H *ᵥ g) i = 0 := by
    exact congrFun (creation_column_on_retained_rows (gapFlag cap.rows) (gapFlag cap.cols)
      H cap.inverse (Pi.single o 1) cap.raw_mul_inverse) ⟨i, hi⟩
  let E : Mat := Δ - Matrix.vecMulVec g (Δ.row o)
  have hs : ∀ i ∉ cap.cols, ∀ j, E i j = 0 := by
    intro i hi j
    by_cases he : i = o
    · subst i
      simp [E, Matrix.vecMulVec_apply, Matrix.row_apply, hg₀]
    · have hin : i ∉ insert o cap.cols := by simp [he, hi]
      have hD : Δ i j = 0 := by
        simp [Δ, live.output_absent (fun hm => hin (hcolsL hm)),
          zero.output_absent (fun hm => hin (hcolsZ hm))]
      simp [E, Matrix.vecMulVec_apply, hD, hg i hi, Pi.single_eq_of_ne he]
  have hE : E = 0 := by
    apply cap.solve_unique _ _ hs (fun _ _ _ => rfl)
    intro i hi j
    change (H * E) i j = (H * (0 : Mat)) i j
    have hD : (H * Δ) i j = 0 := by
      rw [show Δ = live.physicalInverse - zero.physicalInverse from rfl, mul_sub,
        Matrix.sub_apply, live.row_equation (hrowsL hi), zero.row_equation (hrowsZ hi), sub_self]
    simp [E, mul_sub, Matrix.mul_vecMulVec, Matrix.vecMulVec_apply, hD, hsolve i hi,
      Matrix.mul_zero]
  exact sub_eq_zero.mp hE

end PhysicalSolves

section Inclusive

variable {K : Type*} [Field K] {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat K
local notation "PS" => PowerSeries K
local notation "e₀" => (Pi.single 0 1 : Seat → K)
local notation "eₜ" => (Pi.single (Fin.last w) 1 : Seat → K)

private theorem gap_board_entry_at_flags {H : Mat} (B : OrdinaryGapBoard H)
    (c : B.cols) (r : B.rows) : B.physicalInverse c r = -B.inverse c r := by
  classical
  rw [gap_board_inverse_eq, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · change -((1 : Mat) c c * B.inverse c r * (1 : Mat) r r) = _
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, mul_one]
    · intro j _ hj
      have hne : (j : Seat) ≠ c := fun he => hj (Subtype.ext he)
      simp [gapInclude, gapSelect, gapFlag, Matrix.one_apply, hne]
    · simp
  · intro i _ hi
    have hne : (i : Seat) ≠ r := fun he => hi (Subtype.ext he)
    simp [gapSelect, gapFlag, Matrix.one_apply, hne]
  · simp

/-- A square cut of the actual zero lists is witnessed on their matched rows and columns.
Both exterior flags are allowed to be present. -/
def OrdinaryGapBoard.HasZeroCut {H : Mat} (Z : OrdinaryGapBoard H) : Prop :=
  ∃ L : ℕ, 0 < L ∧ L ≤ w ∧ ∃ e : Z.rows ≃ Z.cols,
    HasSquareCutBefore (fun i : Z.rows => (i : Seat).val) (fun i : Z.rows => (e i : Seat).val) L

/-- A genuine weak cut kills the top corner of the complete inverse. Losing either
outside flag does so directly. No regularity of lower crossing entries is asserted. -/
theorem ordinary_weak_zero_raw_corner {H : Mat} (Z : OrdinaryGapBoard H)
    (hH : H.IsLowerTriangular)
    (hZ : 0 ∉ Z.cols ∨ Fin.last w ∉ Z.rows ∨ Z.HasZeroCut) :
    Z.physicalInverse 0 (Fin.last w) = 0 := by
  rcases hZ with hcol | hrow | ⟨L, hL, hLw, e, hc⟩
  · exact Z.output_absent hcol
  · exact Z.input_absent hrow
  by_cases hr : Fin.last w ∈ Z.rows
  · by_cases hcol : 0 ∈ Z.cols
    · let r : Z.rows := ⟨Fin.last w, hr⟩
      let c : Z.cols := ⟨0, hcol⟩
      let A := (H.submatrix (gapFlag Z.rows) (gapFlag Z.cols)).submatrix id e
      let B := Z.inverse.submatrix e id
      have hBA : B * A = 1 := by
        change Z.inverse.submatrix e id *
          (H.submatrix (gapFlag Z.rows) (gapFlag Z.cols)).submatrix id e = 1
        rw [← Matrix.submatrix_mul Z.inverse _ e id e Function.bijective_id,
          Z.inverse_mul_raw, Matrix.submatrix_one_equiv]
      let _ : Invertible A := invertibleOfLeftInverse _ _ hBA
      let tag (i : Z.rows) : ℕ := if (i : Seat).val < L then 1 else 0
      have hbt : A.BlockTriangular tag := by
        intro i j hij
        dsimp only [tag] at hij
        have hi : (i : Seat).val < L := by
          by_contra! hn
          rw [ite_eq_right (not_lt_of_ge hn)] at hij
          omega
        have hj : L ≤ (j : Seat).val := by
          by_contra! hn
          rw [ite_eq_left hn] at hij
          split_ifs at hij <;> omega
        have hej : L ≤ (e j : Seat).val := by
          by_contra! hn
          have ht := (hc j).mpr hn
          change (j : Seat).val < L at ht
          exact (not_lt_of_ge hj) ht
        change H (i : Seat) (e j : Seat) = 0
        exact hH (show (i : Seat) < (e j : Seat) from by
          change (i : Seat).val < (e j : Seat).val
          omega)
      have hinv := Matrix.blockTriangular_inv_of_blockTriangular hbt
      rw [Matrix.inv_eq_left_inv hBA] at hinv
      have hcr : (e.symm c : Seat).val < L := by
        apply (hc (e.symm c)).mpr
        change (e (e.symm c) : Seat).val < L
        rw [e.apply_symm_apply]
        exact hL
      have hrr : L ≤ (r : Seat).val := hLw
      have ht : tag r < tag (e.symm c) := by
        change (if (r : Seat).val < L then 1 else 0) <
          (if (e.symm c : Seat).val < L then 1 else 0)
        rw [ite_eq_right (not_lt_of_ge hrr), ite_eq_left hcr]
        decide
      have hz := hinv ht
      change Z.inverse (e (e.symm c)) r = 0 at hz
      rw [e.apply_symm_apply] at hz
      have hp := gap_board_entry_at_flags Z c r
      change Z.physicalInverse 0 (Fin.last w) = -Z.inverse c r at hp
      rwa [hz, neg_zero] at hp
    · exact Z.output_absent hcol
  · exact Z.input_absent hr

private theorem normalized_sub (G : Matˣ) (A B : Mat) :
    normalizedInverse G (A - B) = normalizedInverse G A - normalizedInverse G B := by
  simp only [normalizedInverse, mul_sub, sub_mul]

private theorem normalized_smul (G : Matˣ) (χ : K) (A : Mat) :
    normalizedInverse G (χ • A) = χ • normalizedInverse G A := by
  simp only [normalizedInverse, Matrix.mul_smul, Matrix.smul_mul]

/-- The exact live-to-zero difference is supported in the first output row in the *actual*
cap gauge. The column annihilated by the retained row equations is the actual creation column. -/
theorem ordinary_normalized_gap_first_row {H : Mat}
    (cap live zero : OrdinaryGapBoard H) (g : PSˣ)
    (hg : (capSeriesGauge w g : Mat) *ᵥ e₀ = creationColumn cap.physicalInverse H e₀)
    (hzero : 0 ∉ cap.cols) (hrowsL : cap.rows ⊆ live.rows) (hrowsZ : cap.rows ⊆ zero.rows)
    (hcolsL : live.cols ⊆ insert 0 cap.cols) (hcolsZ : zero.cols ⊆ insert 0 cap.cols) :
    ∃ r : Seat → K, normalizedInverse (capSeriesGauge w g) live.physicalInverse -
      normalizedInverse (capSeriesGauge w g) zero.physicalInverse = Matrix.vecMulVec e₀ r := by
  let G := capSeriesGauge w g
  let Δ := live.physicalInverse - zero.physicalInverse
  have hΔ : Δ = Matrix.vecMulVec (creationColumn cap.physicalInverse H e₀) (Δ.row 0) :=
    ordinary_raw_live_zero_gap cap live zero 0 hzero hrowsL hrowsZ hcolsL hcolsZ
  refine ⟨Δ.row 0 ᵥ* (G : Mat), ?_⟩
  change normalizedInverse G live.physicalInverse - normalizedInverse G zero.physicalInverse = _
  rw [← normalized_sub]
  change normalizedInverse G Δ = _
  conv_lhs => rw [hΔ]
  rw [normalizedInverse, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← hg,
    Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

private theorem gap_series_last_row (p : PS) :
    eₜ ᵥ* powerSeriesToeplitz w p = coframeRow w p := by
  rw [Matrix.single_one_vecMul]
  funext j
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n p) (w + 1) (Fin.last w) j =
    PowerSeries.coeff j.rev.val p
  have hj : j.val ≤ w := Nat.lt_succ_iff.mp j.isLt
  simp [hj, Fin.val_rev]

private theorem gap_series_row_last (p : PS) :
    coframeRow w p (Fin.last w) = PowerSeries.constantCoeff p := by
  simp only [coframeRow, coframeColumn, Fin.rev_last, Fin.val_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- A unit triangular cap gauge preserves the full northeast corner. -/
theorem gap_normalized_corner (g : PSˣ) (hg : PowerSeries.constantCoeff (g : PS) = 1)
    (P : Mat) : normalizedInverse (capSeriesGauge w g) P 0 (Fin.last w) = P 0 (Fin.last w) := by
  have hh := ordinary_normalized_cap_last_column g (windowSeries (P *ᵥ eₜ)) P hg
    (coframe_column_window_series _).symm
  have h := congrFun hh (0 : Seat)
  rw [Matrix.mulVec_single_one] at h
  change normalizedInverse (capSeriesGauge w g) P 0 (Fin.last w) =
    PowerSeries.coeff 0 ((↑g⁻¹ : PS) * windowSeries (P *ᵥ eₜ)) at h
  have hi : PowerSeries.constantCoeff (↑g⁻¹ : PS) = 1 := by
    simpa only [map_mul, map_one, hg, mul_one] using
      congrArg (fun p : PS => PowerSeries.constantCoeff p) (Units.inv_mul g)
  have hcol : PowerSeries.constantCoeff (windowSeries (P *ᵥ eₜ)) = P 0 (Fin.last w) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, windowSeries, PowerSeries.coeff_mk,
      dite_eq_left (Nat.zero_lt_succ w), Matrix.mulVec_single_one]
    rfl
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hi, hcol, one_mul] using h

/-- The physical frame turn is additive on the difference of two heads. -/
theorem gap_frame_turn_sub (g h : PSˣ) (A B : Mat) :
    ordinaryCapFrameTurn g h (A - B) =
      ordinaryCapFrameTurn g h A - ordinaryCapFrameTurn g h B := by
  have ht : ordinaryCapTurn (A - B) = ordinaryCapTurn A - ordinaryCapTurn B := rfl
  simp only [ordinaryCapFrameTurn, ht, mul_sub, sub_mul]

private theorem gap_turn_row_outer (r : Seat → K) :
    ordinaryCapTurn (Matrix.vecMulVec e₀ r) =
      Matrix.vecMulVec (fun i => r i.rev) eₜ := by
  apply Matrix.ext
  intro i j
  change e₀ j.rev * r i.rev = r i.rev * eₜ j
  by_cases hj : j = Fin.last w
  · subst j
    simp
  · have hj' : j.rev ≠ 0 := fun h => hj (Fin.rev_injective (h.trans (Fin.rev_last w).symm))
    rw [Pi.single_eq_of_ne hj', Pi.single_eq_of_ne hj, zero_mul, mul_zero]

/-- Turning a first-row tensor in the two actual frames fixes its row factor
to the reverse of the product of the two cap series. -/
theorem gap_frame_turn_first_row (g h : PSˣ) (r : Seat → K) :
    ordinaryCapFrameTurn g h (Matrix.vecMulVec e₀ r) =
      Matrix.vecMulVec
        (powerSeriesToeplitz w (↑((h * g)⁻¹) : PS) *ᵥ (fun i => r i.rev))
        (coframeRow w ((h : PS) * (g : PS))) := by
  rw [ordinaryCapFrameTurn, gap_turn_row_outer, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    gap_series_last_row, Units.val_mul]

/-- A first-row tensor with a fixed unit extreme row factor is recovered
from its own northeast scalar. -/
theorem gap_first_row_scalar (r v ρ : Seat → K)
    (h : Matrix.vecMulVec e₀ r = Matrix.vecMulVec v ρ)
    (hρ : ρ (Fin.last w) = 1) :
    Matrix.vecMulVec e₀ r = r (Fin.last w) • Matrix.vecMulVec e₀ ρ := by
  have hr (j : Seat) : r j = v 0 * ρ j := by
    have hh := congrFun (congrFun h (0 : Seat)) j
    simpa [Matrix.vecMulVec_apply] using hh
  apply Matrix.ext
  intro i j
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hr, hρ, mul_one]
  ring

/-- Applying the two actual retained cap solves and whole reflection determines both cleared
nonspanning live-to-zero gaps. The raw live corner is the monic connected Schur corner; the raw
zero corner is proved from a genuine weak cut or an actual missing endpoint. -/
theorem ordinary_paired_cleared_zero_gaps {H Hopp : Mat}
    (cap live zero : OrdinaryGapBoard H) (capOpp liveOpp zeroOpp : OrdinaryGapBoard Hopp)
    (g h : PSˣ) (χ : K) (hχ : χ ≠ 0)
    (hg0 : PowerSeries.constantCoeff (g : PS) = 1)
    (hh0 : PowerSeries.constantCoeff (h : PS) = 1)
    (hg : (capSeriesGauge w g : Mat) *ᵥ e₀ = creationColumn cap.physicalInverse H e₀)
    (hh : (capSeriesGauge w h : Mat) *ᵥ e₀ = creationColumn capOpp.physicalInverse Hopp e₀)
    (hc0 : 0 ∉ cap.cols) (hco0 : 0 ∉ capOpp.cols)
    (hrL : cap.rows ⊆ live.rows) (hrZ : cap.rows ⊆ zero.rows)
    (hroL : capOpp.rows ⊆ liveOpp.rows) (hroZ : capOpp.rows ⊆ zeroOpp.rows)
    (hcL : live.cols ⊆ insert 0 cap.cols) (hcZ : zero.cols ⊆ insert 0 cap.cols)
    (hcoL : liveOpp.cols ⊆ insert 0 capOpp.cols) (hcoZ : zeroOpp.cols ⊆ insert 0 capOpp.cols)
    (hturnL : ordinaryCapTurn liveOpp.physicalInverse = live.physicalInverse)
    (hturnZ : ordinaryCapTurn zeroOpp.physicalInverse = zero.physicalInverse)
    (hturnLo : ordinaryCapTurn live.physicalInverse = liveOpp.physicalInverse)
    (hturnZo : ordinaryCapTurn zero.physicalInverse = zeroOpp.physicalInverse)
    (hp : H.IsLowerTriangular) (hpo : Hopp.IsLowerTriangular)
    (hz : 0 ∉ zero.cols ∨ Fin.last w ∉ zero.rows ∨ zero.HasZeroCut)
    (hzo : 0 ∉ zeroOpp.cols ∨ Fin.last w ∉ zeroOpp.rows ∨ zeroOpp.HasZeroCut)
    (hl : live.physicalInverse 0 (Fin.last w) = -χ⁻¹)
    (hlo : liveOpp.physicalInverse 0 (Fin.last w) = -χ⁻¹) :
    let V := normalizedInverse (capSeriesGauge w g) live.physicalInverse
    let Z := normalizedInverse (capSeriesGauge w g) zero.physicalInverse
    let Vo := normalizedInverse (capSeriesGauge w h) liveOpp.physicalInverse
    let Zo := normalizedInverse (capSeriesGauge w h) zeroOpp.physicalInverse
    χ • Z = χ • V + coframeTensor w 1 ((g : PS) * (h : PS)) ∧
      χ • Zo = χ • Vo + coframeTensor w 1 ((h : PS) * (g : PS)) := by
  intro V Z Vo Zo
  obtain ⟨r, hr⟩ := ordinary_normalized_gap_first_row cap live zero g hg hc0 hrL hrZ hcL hcZ
  obtain ⟨ro, hro⟩ := ordinary_normalized_gap_first_row capOpp liveOpp zeroOpp h hh hco0
    hroL hroZ hcoL hcoZ
  change V - Z = Matrix.vecMulVec e₀ r at hr
  change Vo - Zo = Matrix.vecMulVec e₀ ro at hro
  have hrew := congrArg (ordinaryCapFrameTurn g h) hro
  change ordinaryCapFrameTurn g h
    (normalizedInverse (capSeriesGauge w h) liveOpp.physicalInverse -
      normalizedInverse (capSeriesGauge w h) zeroOpp.physicalInverse) = _ at hrew
  rw [gap_frame_turn_sub, ordinary_cap_frame_turn_normalized, ordinary_cap_frame_turn_normalized,
    hturnL, hturnZ, gap_frame_turn_first_row] at hrew
  change V - Z = _ at hrew
  have hrewO := congrArg (ordinaryCapFrameTurn h g) hr
  change ordinaryCapFrameTurn h g
    (normalizedInverse (capSeriesGauge w g) live.physicalInverse -
      normalizedInverse (capSeriesGauge w g) zero.physicalInverse) = _ at hrewO
  rw [gap_frame_turn_sub, ordinary_cap_frame_turn_normalized, ordinary_cap_frame_turn_normalized,
    hturnLo, hturnZo, gap_frame_turn_first_row] at hrewO
  change Vo - Zo = _ at hrewO
  have hρ : coframeRow w ((h : PS) * (g : PS)) (Fin.last w) = 1 := by
    rw [gap_series_row_last, map_mul, hh0, hg0, mul_one]
  have hρo : coframeRow w ((g : PS) * (h : PS)) (Fin.last w) = 1 := by
    rw [gap_series_row_last, map_mul, hg0, hh0, mul_one]
  have hscalar := gap_first_row_scalar r _ _ (hr.symm.trans hrew) hρ
  have hscalarO := gap_first_row_scalar ro _ _ (hro.symm.trans hrewO) hρo
  have hrw : r (Fin.last w) = -χ⁻¹ := by
    have he := congrFun (congrFun hr (0 : Seat)) (Fin.last w)
    change normalizedInverse (capSeriesGauge w g) live.physicalInverse 0 (Fin.last w) -
      normalizedInverse (capSeriesGauge w g) zero.physicalInverse 0 (Fin.last w) =
      e₀ 0 * r (Fin.last w) at he
    rw [gap_normalized_corner g hg0, gap_normalized_corner g hg0, hl,
      ordinary_weak_zero_raw_corner zero hp hz, sub_zero, Pi.single_eq_same, one_mul] at he
    exact he.symm
  have hrow : ro (Fin.last w) = -χ⁻¹ := by
    have he := congrFun (congrFun hro (0 : Seat)) (Fin.last w)
    change normalizedInverse (capSeriesGauge w h) liveOpp.physicalInverse 0 (Fin.last w) -
      normalizedInverse (capSeriesGauge w h) zeroOpp.physicalInverse 0 (Fin.last w) =
      e₀ 0 * ro (Fin.last w) at he
    rw [gap_normalized_corner h hh0, gap_normalized_corner h hh0, hlo,
      ordinary_weak_zero_raw_corner zeroOpp hpo hzo, sub_zero, Pi.single_eq_same, one_mul] at he
    exact he.symm
  have hc : coframeColumn w (1 : PS) = e₀ := by
    funext i
    by_cases hi : i = 0
    · subst i; simp [coframeColumn]
    · have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [coframeColumn, PowerSeries.coeff_one, hi, hn]
  have hcleared (V Z : Mat) (p : PS)
      (he : V - Z = (-χ⁻¹) • Matrix.vecMulVec e₀ (coframeRow w p)) :
      χ • Z = χ • V + coframeTensor w 1 p := by
    have hh := congrArg (fun A : Mat => χ • A) he
    simp only [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hχ, neg_one_smul] at hh
    rw [coframeTensor, hc]
    rw [sub_eq_iff_eq_add] at hh
    rw [hh]
    abel
  constructor
  · apply hcleared
    rw [hr, hscalar, hrw, mul_comm (g : PS)]
  · apply hcleared
    rw [hro, hscalarO, hrow, mul_comm (h : PS)]

/-- The row-replacement and bordered live inverse formulas combine in the original moving
gauge, exactly giving the cleared live-reference receipt. `hborder` is the physical
connected Schur decomposition, independent of any mate residue observation. -/
theorem ordinary_cleared_live_reference {H : Mat}
    (pr cap live : OrdinaryGapBoard H) (g : PSˣ) (R L d : PS) (χ : K)
    (hcols : pr.cols = cap.cols)
    (hrows : ∀ i ∈ cap.rows, i ≠ Fin.last w → i ∈ pr.rows)
    (hd : cap.physicalInverse.col (Fin.last w) = coframeColumn w d)
    (hL : (fun j => (1 : Mat) (Fin.last w) j + (H * pr.physicalInverse) (Fin.last w) j) =
      coframeRow w L)
    (hg : (g : PS) = R + PowerSeries.C χ * d)
    (hborder : χ • live.physicalInverse =
      χ • pr.physicalInverse - coframeTensor w R L) :
    χ • normalizedInverse (capSeriesGauge w g) live.physicalInverse =
      χ • normalizedInverse (capSeriesGauge w g) cap.physicalInverse -
        coframeTensor w 1 (L * (g : PS)) := by
  have hrep := ordinary_raw_row_replacement pr cap hcols (Fin.last w) hrows
  rw [hd, hL] at hrep
  change cap.physicalInverse = pr.physicalInverse + coframeTensor w d L at hrep
  have hT : coframeTensor w (g : PS) L =
      coframeTensor w R L + χ • coframeTensor w d L := by
    apply Matrix.ext
    intro i j
    simp only [coframeTensor, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, coframeColumn, hg, map_add, PowerSeries.coeff_C_mul]
    ring
  have hraw : χ • live.physicalInverse =
      χ • cap.physicalInverse - coframeTensor w (g : PS) L := by
    rw [hborder, hrep, hT, smul_add]
    abel
  have hen := congrArg (normalizedInverse (capSeriesGauge w g)) hraw
  rw [normalized_smul, normalized_sub, normalized_smul] at hen
  change χ • normalizedInverse (capSeriesGauge w g) live.physicalInverse =
    χ • normalizedInverse (capSeriesGauge w g) cap.physicalInverse -
      (powerSeriesToeplitz w (↑g⁻¹ : PS) * coframeTensor w (g : PS) L *
        powerSeriesToeplitz w (g : PS)) at hen
  rw [power_series_toeplitz_mul_coframe_tensor, Units.inv_mul] at hen
  exact hen
/-- The connected Schur decomposition supplies the cleared physical live inverse in the
literal ambient flags. The two coframes are identified by their creation and residual
vectors; neither identification uses an equality with the mate's individual cap. -/
theorem ordinary_cleared_connected_border {I : Type*} [Fintype I] [DecidableEq I]
    (H : Mat) (rows cols : (I ⊕ Unit) ↪ Seat) (B : Matrix I I K)
    (hAB : H.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (R L : PS)
    (hR : placedAnchorOutput cols B (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))) =
      coframeColumn w R)
    (hL : placedAnchorInput rows B (fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))) =
      coframeRow w L) :
    let χ := anchorSchur B (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ())))
      (fun j => H (rows (Sum.inr ())) (cols (Sum.inl j)))
      (H (rows (Sum.inr ())) (cols (Sum.inr ())))
    χ ≠ 0 →
    χ • embeddedNegativeInverse rows cols (H.submatrix rows cols)⁻¹ =
      χ • embeddedNegativeInverse (Function.Embedding.inl.trans rows)
        (Function.Embedding.inl.trans cols) B - coframeTensor w R L := by
  intro χ hn
  have h := embedded_negative_anchor_inverse (RingHom.id K) H rows cols B hAB hn
  simp only [Matrix.map_id, RingHom.id_apply, hR, hL] at h
  change embeddedNegativeInverse rows cols (H.submatrix rows cols)⁻¹ =
    embeddedNegativeInverse (Function.Embedding.inl.trans rows)
      (Function.Embedding.inl.trans cols) B - χ⁻¹ • coframeTensor w R L at h
  rw [h, smul_sub, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- The exact three native list operations in one ordinary reading. This uses the actual
full lists and does not prescribe any allocation of the observed mate heads. -/
structure OrdinaryGapBoard.IsLiteralOrdinaryCap {H : Mat}
    (cap live zero : OrdinaryGapBoard H) (s t : Seat) : Prop where
  /-- The cap removes the actual omitted row from the live list. -/
  cap_rows : cap.rows = live.rows.erase s
  /-- The cap removes the true outside initial column. -/
  cap_cols : cap.cols = live.cols.erase 0
  /-- The zero board removes the identical actual row. -/
  zero_rows : zero.rows = live.rows.erase s
  /-- The zero board removes the actual contact column. -/
  zero_cols : zero.cols = live.cols.erase t

private theorem literal_cap_gap_inputs {H : Mat} {cap live zero : OrdinaryGapBoard H}
    {s t : Seat} (h : cap.IsLiteralOrdinaryCap live zero s t) :
    0 ∉ cap.cols ∧ cap.rows ⊆ live.rows ∧ cap.rows ⊆ zero.rows ∧
      live.cols ⊆ insert 0 cap.cols ∧ zero.cols ⊆ insert 0 cap.cols := by
  have hl : live.cols ⊆ insert 0 cap.cols := by
    rw [h.cap_cols]
    intro i hi
    by_cases he : i = 0
    · simp [he]
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hi⟩)
  refine ⟨?_, ?_, ?_, hl, ?_⟩
  · rw [h.cap_cols]
    exact Finset.notMem_erase _ _
  · rw [h.cap_rows]
    exact Finset.erase_subset _ _
  · rw [h.cap_rows, h.zero_rows]
  · rw [h.zero_cols]
    exact (Finset.erase_subset _ _).trans hl

/-- Literal omissions, the actual zero's physical cuts, and both true cap gauges give
the paired cleared live-to-zero relations. The live Schur corners and raw whole turn
are the only live-head observations in this consumer. -/
theorem ordinary_literal_paired_zero_gaps {H Hopp : Mat}
    {cap live zero : OrdinaryGapBoard H} {capOpp liveOpp zeroOpp : OrdinaryGapBoard Hopp}
    {s t so tOpp : Seat}
    (hd : cap.IsLiteralOrdinaryCap live zero s t)
    (hdo : capOpp.IsLiteralOrdinaryCap liveOpp zeroOpp so tOpp)
    (g h : PSˣ) (χ : K) (hχ : χ ≠ 0)
    (hg0 : PowerSeries.constantCoeff (g : PS) = 1)
    (hh0 : PowerSeries.constantCoeff (h : PS) = 1)
    (hg : (capSeriesGauge w g : Mat) *ᵥ e₀ = creationColumn cap.physicalInverse H e₀)
    (hh : (capSeriesGauge w h : Mat) *ᵥ e₀ = creationColumn capOpp.physicalInverse Hopp e₀)
    (hturnL : ordinaryCapTurn liveOpp.physicalInverse = live.physicalInverse)
    (hturnZ : ordinaryCapTurn zeroOpp.physicalInverse = zero.physicalInverse)
    (hp : H.IsLowerTriangular) (hpo : Hopp.IsLowerTriangular)
    (hz : 0 ∉ zero.cols ∨ Fin.last w ∉ zero.rows ∨ zero.HasZeroCut)
    (hzo : 0 ∉ zeroOpp.cols ∨ Fin.last w ∉ zeroOpp.rows ∨ zeroOpp.HasZeroCut)
    (hl : live.physicalInverse 0 (Fin.last w) = -χ⁻¹)
    (hlo : liveOpp.physicalInverse 0 (Fin.last w) = -χ⁻¹) :
    let V := normalizedInverse (capSeriesGauge w g) live.physicalInverse
    let Z := normalizedInverse (capSeriesGauge w g) zero.physicalInverse
    let Vo := normalizedInverse (capSeriesGauge w h) liveOpp.physicalInverse
    let Zo := normalizedInverse (capSeriesGauge w h) zeroOpp.physicalInverse
    χ • Z = χ • V + coframeTensor w 1 ((g : PS) * (h : PS)) ∧
      χ • Zo = χ • Vo + coframeTensor w 1 ((h : PS) * (g : PS)) := by
  have ht (P : Mat) : ordinaryCapTurn (ordinaryCapTurn P) = P := by
    apply Matrix.ext
    intro i j
    change P i.rev.rev j.rev.rev = P i j
    rw [Fin.rev_rev, Fin.rev_rev]
  have hturnLo : ordinaryCapTurn live.physicalInverse = liveOpp.physicalInverse := by
    rw [← hturnL, ht]
  have hturnZo : ordinaryCapTurn zero.physicalInverse = zeroOpp.physicalInverse := by
    rw [← hturnZ, ht]
  obtain ⟨hc0, hrL, hrZ, hcL, hcZ⟩ := literal_cap_gap_inputs hd
  obtain ⟨hco0, hroL, hroZ, hcoL, hcoZ⟩ := literal_cap_gap_inputs hdo
  exact ordinary_paired_cleared_zero_gaps cap live zero capOpp liveOpp zeroOpp g h χ hχ hg0 hh0
    hg hh hc0 hco0 hrL hrZ hroL hroZ hcL hcZ hcoL hcoZ hturnL hturnZ hturnLo hturnZo
    hp hpo hz hzo hl hlo


/-- A square, feasible weak board has its actual cut at every internal equality of prefix
counts. The matching keeps each entire fiber of the prefix test, including scalar units. -/
theorem OrdinaryGapBoard.hasZeroCut_of_prefix_counts {H : Mat} (Z : OrdinaryGapBoard H)
    {L : ℕ} (hL : 0 < L) (hLw : L ≤ w)
    (hsq : Z.rows.card = Z.cols.card)
    (hp : (Z.rows.filter (fun i => i.val < L)).card =
      (Z.cols.filter (fun i => i.val < L)).card) : Z.HasZeroCut := by
  classical
  let tag (S : Finset Seat) (i : S) : Bool := decide ((i : Seat).val < L)
  let ef (S : Finset Seat) (b : Bool) :
      {i : S // tag S i = b} ≃ ↥(S.filter fun i => decide (i.val < L) = b) :=
    { toFun := fun i => ⟨i.val.val, Finset.mem_filter.mpr ⟨i.val.property, i.property⟩⟩
      invFun := fun i => ⟨⟨i.val, (Finset.mem_filter.mp i.property).1⟩,
        (Finset.mem_filter.mp i.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hq : (Z.rows.filter (fun i => ¬ i.val < L)).card =
      (Z.cols.filter (fun i => ¬ i.val < L)).card := by
    have hr := Finset.card_filter_add_card_filter_not (s := Z.rows) (fun i => i.val < L)
    have hc := Finset.card_filter_add_card_filter_not (s := Z.cols) (fun i => i.val < L)
    omega
  have hf (b : Bool) : Fintype.card {i : Z.rows // tag Z.rows i = b} =
      Fintype.card {j : Z.cols // tag Z.cols j = b} := by
    rw [Fintype.card_congr (ef Z.rows b), Fintype.card_congr (ef Z.cols b),
      Fintype.card_coe, Fintype.card_coe]
    cases b
    · simpa only [decide_eq_false_iff_not] using hq
    · simpa only [decide_eq_true_eq] using hp
  let f (b : Bool) : {i : Z.rows // tag Z.rows i = b} ≃
      {j : Z.cols // tag Z.cols j = b} := Fintype.equivOfCardEq (hf b)
  let e : Z.rows ≃ Z.cols := Equiv.ofFiberEquiv f
  refine ⟨L, hL, hLw, e, ?_⟩
  intro (i : ↥Z.rows)
  have h := Equiv.ofFiberEquiv_map f i
  change decide ((e i : Seat).val < L) = decide ((i : Seat).val < L) at h
  change (i : Seat).val < L ↔ (e i : Seat).val < L
  by_cases hi : (i : Seat).val < L
  · have hj := of_decide_eq_true (h.trans (decide_eq_true hi))
    exact iff_of_true hi hj
  · have hj : ¬ (e i : Seat).val < L := fun hj =>
      hi (of_decide_eq_true (h.symm.trans (decide_eq_true hj)))
    exact iff_of_false hi hj

end Inclusive

end SkewRestorationBash
