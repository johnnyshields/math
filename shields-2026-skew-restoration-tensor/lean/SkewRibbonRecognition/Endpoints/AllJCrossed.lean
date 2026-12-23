-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/AllJCrossed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/AllJCrossed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/AllJCrossed.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.AllJFactor
import SkewCoframeRigidity.Unshifted.First

/-!
# The crossed assignment is excluded

Formalizes `shields-2026-skew-ribbon-recognition.tex`, the last two paragraphs of the proof of
`ph:all-J`, and assembles the lemma (`allJStatement`).

In the crossed assignment `ϑ G = Q'` (`crossed_of_allJ_dvd`, with the constant read off at degree
zero).  Clearing the corner `κ`, coefficient `z < M` of this identity is the polynomial identity
`ϑ 𝒜(M, z) = ∑_c 𝒜*(c, top) R_{z - ζ*_c}` between the adjugate of the first board and that of the
half-turn of the second (`crossed_coeff`).

* **Column one.**  If `1` is a column of the first board, at `z = 1` the left side is
  `(-1)^{n-1} ϑ` times the minor with the top row and the column `1` removed, and the right side is
  `(-1)^n` times the board of the half-turn with its top row replaced by the row `1` and sorted.
  Both are feasible boards, so their lowest square-weight parts are their diagonal products with
  coefficient one (`betaBoard_square_initialForm`), and evaluating at `ϑ = 1`, `h_k = 1` gives
  `(-1)^{n-1} = (-1)^n` (`not_crossed_of_col_one`).  These are the Cramer signs of the paper at
  `j = 1`.
* **No column one.**  If `1` is not a column of the second board, differentiate at `z = M - 1` in
  `R_{M-1}`.  The half-turn of the second board has no row `M - 1`, so the right side has
  derivative `κ`.  On the left, the proper corner `T` is free of `R_{M-1}`, the column `M - 1` of
  `T`, when present, is `ϑ` at the row `M - 1` and zero elsewhere, and differentiating the Cramer
  system `T (𝒜(·, top)) = -κ (top letters)` gives `ϑ ∂ 𝒜(M, M - 1) = -κ`
  (`theta_pderiv_adjugate_top`).  So `κ = -κ` (`not_crossed_of_no_col_one`).

Applied with the roles of the two boards chosen by whether `1` is a column of the second, the two
cases exhaust the crossed assignment.

**Differs from the paper's route.**  The paper compares the Cramer signs at every positive column
to show the columns are the even numbers, so that `1` is not a column, and then differentiates.
Here the sign comparison is made at the column `1` only, read from square-weight initial forms
rather than at a positive specialization, and the derivative case needs only that `1` is not a
column of the second board.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Comparison Finset Matrix MvPolynomial

/-! ### Signs of feasible boards -/

section Signs

/-- The letter board `(R_{u_i - v_j})` over the coherent ring. -/
noncomputable def letterBoard {m : ℕ} (u v : Fin m → ℤ) : Matrix (Fin m) (Fin m) CohRing :=
  Matrix.of fun i j => letterOf (X : ℕ → CohRing) (u i - v j)

theorem physBack_letterOf (k : ℤ) :
    SkewCoframeRigidity.Unshifted.physBack (letterOf (X : ℕ → CohRing) k) = complete k := by
  unfold letterOf
  split_ifs with hk
  · rw [map_zero, complete_of_neg hk]
  · rcases eq_or_lt_of_le (not_lt.mp hk) with h0 | hpos
    · subst h0; simp [SkewCoframeRigidity.Unshifted.physBack]
    · simp only [SkewCoframeRigidity.Unshifted.physBack, MvPolynomial.aeval_X]
      rw [dif_neg (by omega)]
      simp only [complete, Base.complete_of_pos hpos, integerLift]
      exact (MvPolynomial.map_X _ _).symm

theorem physBack_det_letterBoard {m : ℕ} (u v : Fin m → ℤ) :
    SkewCoframeRigidity.Unshifted.physBack (letterBoard u v).det = (betaBoard u v).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [letterBoard, betaBoard, physBack_letterOf]

theorem eval_prod_complete {m : ℕ} (d : Fin m → ℤ) (hd : ∀ i, 0 ≤ d i) :
    MvPolynomial.aeval (fun _ : ℕ+ => (1 : ℚ)) (∏ i, complete (d i)) = 1 := by
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rcases eq_or_lt_of_le (hd i) with h0 | hpos
  · rw [← h0, complete_zero, map_one]
  · simp only [complete, Base.complete_of_pos hpos, integerLift]
    erw [MvPolynomial.map_X, MvPolynomial.aeval_X]

/-- **Two feasible boards are never opposite.**  Their lowest square-weight parts are their
diagonal products, which evaluate to one. -/
theorem betaBoard_det_ne_neg {m m' : ℕ} {u v : Fin m → ℤ} {u' v' : Fin m' → ℤ}
    (hu : StrictAnti u) (hv : StrictAnti v) (hf : ∀ i, v i ≤ u i)
    (hu' : StrictAnti u') (hv' : StrictAnti v') (hf' : ∀ i, v' i ≤ u' i) :
    (betaBoard u v).det ≠ -(betaBoard u' v').det := by
  intro h
  have h0 := betaBoard_det_ne_zero u' v' hu' hv' hf'
  have hC : (MvPolynomial.C (-1 : ℚ) : CompleteRing) ≠ 0 := by simp
  have e : (betaBoard u v).det = (betaBoard u' v').det * MvPolynomial.C (-1) := by
    rw [h]; simp
  have hi := congrArg (Base.initialForm Base.squareWeight.generatorWeight) e
  rw [Base.initialForm_mul h0 hC, Base.initialForm_eq_of_homogeneous hC
      (MvPolynomial.isWeightedHomogeneous_C _ _), betaBoard_square_initialForm _ _ hu hv hf,
    betaBoard_square_initialForm _ _ hu' hv' hf'] at hi
  have := congrArg (MvPolynomial.aeval (fun _ : ℕ+ => (1 : ℚ))) hi
  rw [map_mul, eval_prod_complete _ (fun i => by have := hf i; omega),
    eval_prod_complete _ (fun i => by have := hf' i; omega)] at this
  norm_num at this

end Signs

/-! ### The crossed coefficient identity -/

section Identity

variable {n : ℕ}

local notation "ι" => algebraMap CohRing CohField

theorem cohCorner_rotation (D : BetaDiagram (n + 1)) : cohCorner D.rotation = cohCorner D :=
  cornerOf_rotation _ D

theorem span_rotation_betaDiagramOf (P : Profile n) :
    (span (betaDiagramOf P).rotation : ℤ) = P.xi 0 := by
  rw [span_rotation, span_betaDiagramOf]

/-- **The crossed identity at coefficient `z`, with the corner cleared.** -/
theorem crossed_coeff {V V' : Profile n} (h : V.schur = V'.schur)
    (hA : Associated (coframe (betaDiagramOf V)) (numerator (betaDiagramOf V').rotation))
    {z : ℕ} (hz : (z : ℤ) < V'.xi 0) :
    X 0 * keyAdj (betaDiagramOf V) (V.xi 0) z =
      ∑ c, adjugate (fm (betaDiagramOf V').rotation) c 0 *
        letterOf (X : ℕ → CohRing) ((z : ℤ) - (betaDiagramOf V').rotation.col c) := by
  set D := betaDiagramOf V
  set R := (betaDiagramOf V').rotation
  have hRn : R.col (Fin.last n) = 0 :=
    BetaDiagram.rotation_col_last _ V'.zeta_last
  have hR : R.Connected := (betaDiagramOf_connected V').rotation
  obtain ⟨u, hu⟩ := hA
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hr] at hu
  have h0 := congrArg (fun p => p.coeff 0) hu
  simp only [Polynomial.coeff_mul_C, coframe_coeff_zero, one_mul] at h0
  rw [show numerator R = numeratorOf cohLetters R from rfl, numeratorOf_coeff_zero] at h0
  have hz' := congrArg (fun p => p.coeff z) hu
  simp only [Polynomial.coeff_mul_C] at hz'
  rw [h0] at hz'
  have hG := keyAdj_top D V.zeta_last (betaDiagramOf_connected V) z
  rw [keyAdj_top_zero D V.zeta_last] at hG
  have hsR : (span R : ℤ) = V'.xi 0 := span_rotation_betaDiagramOf V'
  have hQ := keyAdj_numerator R hRn hR (z := z) (by exact_mod_cast (show (z : ℤ) < span R by omega))
  rw [keyAdj_top_zero R hRn, cohCorner_rotation, ← cohCorner_eq_of_profile h] at hQ
  apply IsFractionRing.injective CohRing CohField
  rw [hQ, map_mul, ← hz', ← mul_assoc, ← hG]
  change ι (X 0) * _ = _ * cohLetters 0
  rw [show cohLetters 0 = ι (X 0) from rfl, mul_comm]
  rfl

end Identity

/-! ### Column one -/

section ColumnOne

variable {n : ℕ}

theorem letterBoard_submatrix {m : ℕ} (D : BetaDiagram (m + 1)) (f g : Fin m → Fin (m + 1)) :
    (fm D).submatrix f g = letterBoard (fun k => D.row (f k)) (fun k => D.col (g k)) := by
  ext i j; rfl

/-- The right side at `z`: the half-turn board with its top row replaced by the row `z`, read
by Laplace expansion along the last row. -/
theorem sum_adjugate_eq_det (R : BetaDiagram (n + 1)) (z : ℤ) :
    ∑ c, adjugate (fm R) c 0 * letterOf (X : ℕ → CohRing) (z - R.col c) =
      (-1) ^ n * (letterBoard (Fin.snoc (fun k : Fin n => R.row k.succ) z) R.col).det := by
  rw [det_succ_row _ (Fin.last n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [adjugate_fin_succ_eq_det_submatrix]
  have e : (letterBoard (Fin.snoc (fun k : Fin n => R.row k.succ) z) R.col).submatrix
      (Fin.last n).succAbove c.succAbove = (fm R).submatrix Fin.succ c.succAbove := by
    ext i j
    simp [letterBoard, Fin.succAbove_last, fullMatrixOf]
  rw [e]
  simp only [letterBoard, Matrix.of_apply, Fin.snoc_last, Fin.val_last, Fin.val_zero, zero_add]
  have hs : ((-1 : CohRing) ^ n) * (-1) ^ (n + (c : ℕ)) = (-1) ^ (c : ℕ) := by
    rw [pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  rw [Fin.succAbove_zero]
  linear_combination (-(letterOf (X : ℕ → CohRing) (z - R.col c) *
    ((fm R).submatrix Fin.succ c.succAbove).det)) * hs

end ColumnOne

/-! ### The derivative in the letter below the top -/

section Derivative

variable {n : ℕ} (D : BetaDiagram (n + 1)) (hn : D.col (Fin.last n) = 0) {m : ℕ}
  (hm : (m : ℤ) + 1 = D.row 0) (hm1 : 1 ≤ m)

local notation "∂" => pderiv m

include hn hm hm1 in
/-- The proper corner is free of `R_{M-1}`. -/
theorem pderiv_properMatrix (i j : Fin n) :
    ∂ (properMatrixOf (X : ℕ → CohRing) D i j) = 0 := by
  change ∂ (letterOf X (D.row i.succ - D.col j.castSucc)) = 0
  rw [pderiv_letterOf (by omega), if_neg]
  have h1 : D.row i.succ < D.row 0 := D.row_strictAnti (Fin.succ_pos i)
  have h2 : D.col (Fin.last n) < D.col j.castSucc := D.col_strictAnti (Fin.castSucc_lt_last j)
  omega

include hn hm1 in
theorem pderiv_topVec (i : Fin n) :
    ∂ (topVecOf (X : ℕ → CohRing) D i) = if D.row i.succ = m then 1 else 0 := by
  change ∂ (letterOf X (D.row i.succ - D.col (Fin.last n))) = _
  rw [pderiv_letterOf (by omega), hn, sub_zero]

include hn hm hm1 in
theorem pderiv_cohCorner : ∂ (cohCorner D) = 0 := by
  change ∂ ((-1) ^ n * (properMatrixOf (X : ℕ → CohRing) D).det) = 0
  rw [Derivation.leibniz, pderiv_det]
  simp [pderiv_properMatrix D hn hm hm1]

include hn hm hm1 in
/-- **The differentiated Cramer system.**  `T ∂w = -κ ∂(top)`. -/
theorem properMatrix_mulVec_pderiv (i : Fin n) :
    (properMatrixOf (X : ℕ → CohRing) D *ᵥ fun j => ∂ (adjugate (fm D) j.castSucc 0)) i =
      -(cohCorner D * if D.row i.succ = m then 1 else 0) := by
  have h := properMatrix_mulVec_adjCol D 0 i
  rw [if_neg (Fin.succ_ne_zero i), mul_zero, zero_sub, adjugate_last_top] at h
  have h' := congrArg ∂ h
  simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
    pderiv_properMatrix D hn hm hm1, mul_zero, add_zero, map_neg,
    pderiv_cohCorner D hn hm hm1] at h'
  rw [pderiv_topVec D hn hm1] at h'
  simp only [Matrix.mulVec, dotProduct]
  rw [← h']
  try exact Finset.sum_congr rfl fun j _ => by ring

theorem properDet_ne_zero (hD : D.Connected) : (properMatrixOf (X : ℕ → CohRing) D).det ≠ 0 :=
  fun h0 => cohCorner_ne_zero hD (by change (-1) ^ n * _ = _; rw [h0, mul_zero])

include hn hm hm1 in
/-- With no row `M - 1` the top column of the adjugate is free of `R_{M-1}`. -/
theorem pderiv_adjugate_top_of_no_row (hD : D.Connected) (hrow : ∀ i : Fin n, D.row i.succ ≠ m)
    (c : Fin (n + 1)) : ∂ (adjugate (fm D) c 0) = 0 := by
  cases c using Fin.lastCases with
  | last => rw [adjugate_last_top]; exact pderiv_cohCorner D hn hm hm1
  | cast j =>
    set T := properMatrixOf (X : ℕ → CohRing) D
    set y : Fin n → CohRing := fun j => ∂ (adjugate (fm D) j.castSucc 0)
    have hTy : T *ᵥ y = 0 := funext fun i => by
      rw [properMatrix_mulVec_pderiv D hn hm hm1, if_neg (hrow i)]; simp
    have h := congrArg (adjugate T *ᵥ ·) hTy
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
    have := congrFun h j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (properDet_ne_zero D hD)

include hn hm hm1 in
/-- With the row and the column `M - 1` both present, `ϑ ∂ 𝒜(M, M - 1) = -κ`. -/
theorem theta_pderiv_adjugate_top (hD : D.Connected) (h0 : 0 < n)
    (hrow : D.row (Fin.succ ⟨0, h0⟩) = m) (hcol : D.col (Fin.castSucc ⟨0, h0⟩) = m) :
    X 0 * ∂ (adjugate (fm D) (Fin.castSucc ⟨0, h0⟩) 0) = -cohCorner D := by
  set T := properMatrixOf (X : ℕ → CohRing) D
  set o : Fin n := ⟨0, h0⟩
  set y : Fin n → CohRing := fun j => ∂ (adjugate (fm D) j.castSucc 0)
  set e : Fin n → CohRing := Pi.single o 1
  have hrow' : ∀ i : Fin n, D.row i.succ = m ↔ i = o := fun i => by
    constructor
    · intro hi
      by_contra hio
      have : o < i := lt_of_le_of_ne (show o ≤ i from Fin.le_def.mpr (Nat.zero_le _)) (Ne.symm hio)
      have := D.row_strictAnti (Fin.succ_lt_succ_iff.mpr this)
      omega
    · rintro rfl; exact hrow
  have hTy : T *ᵥ y = (-cohCorner D) • e := funext fun i => by
    rw [properMatrix_mulVec_pderiv D hn hm hm1]
    by_cases hi : i = o
    · subst hi; simp [e, hrow]
    · rw [if_neg (fun h => hi ((hrow' i).1 h))]; simp [e, hi]
  have hcolT : (fun i => T i o) = (X 0 : CohRing) • e := funext fun i => by
    change letterOf X (D.row i.succ - D.col o.castSucc) = _
    rw [hcol]
    by_cases hi : i = o
    · subst hi; rw [hrow, sub_self]; simp [e, letterOf]
    · have : D.row i.succ < D.row o.succ :=
        D.row_strictAnti (Fin.succ_lt_succ_iff.mpr (lt_of_le_of_ne (show o ≤ i from Fin.le_def.mpr (Nat.zero_le _)) (Ne.symm hi)))
      rw [letterOf, if_pos (by omega)]; simp [e, hi]
  have hcr : T.det • y = cramer T (T *ᵥ y) := by
    rw [cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have h1 := congrFun hcr o
  rw [Pi.smul_apply, smul_eq_mul, cramer_apply, hTy, det_updateCol_smul] at h1
  have h2 : X 0 * (T.updateCol o e).det = T.det := by
    rw [← det_updateCol_smul, ← hcolT, updateCol_eq_self]
  have hT := properDet_ne_zero D hD
  apply mul_left_cancel₀ hT
  linear_combination (X 0 : CohRing) * h1 - cohCorner D * h2

end Derivative

/-! ### Excluding the crossed assignment -/

section Exclusion

variable {n : ℕ}

open SkewCoframeRigidity.Unshifted in
theorem physBack_theta : physBack (X 0 : CohRing) = 1 := by simp [physBack]

theorem two_mul_ne_zero_of_ne {x : CohRing} (hx : x ≠ 0) : x ≠ -x := by
  intro h
  have : (2 : CohRing) * x = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h2 | h2
  · exact two_ne_zero h2
  · exact hx h2

/-- **No column one on the second board.**  The derivative in `R_{M-1}` of the crossed identity
at `z = M - 1` is `κ` on the right and `0` or `-κ` on the left. -/
theorem not_crossed_of_no_col_one {W W' : Profile n} (hM : W.xi 0 = W'.xi 0) (h3 : 3 ≤ W.xi 0)
    (h : W.schur = W'.schur) (hn0 : 0 < n)
    (hA : Associated (coframe (betaDiagramOf W)) (numerator (betaDiagramOf W').rotation))
    (hno : ∀ c, W'.zeta c ≠ 1) : False := by
  set D := betaDiagramOf W
  set R := (betaDiagramOf W').rotation
  set m : ℕ := (W.xi 0 - 1).toNat
  have hmZ : (m : ℤ) = W.xi 0 - 1 := by omega
  have hm1 : 1 ≤ m := by omega
  have hRn : R.col (Fin.last n) = 0 := BetaDiagram.rotation_col_last _ W'.zeta_last
  have hR : R.Connected := (betaDiagramOf_connected W').rotation
  have hR0 : (m : ℤ) + 1 = R.row 0 := by
    change _ = (betaDiagramOf W').largestLabel - W'.zeta (Fin.rev 0)
    rw [largestLabel_betaDiagramOf, Fin.rev_zero, W'.zeta_last]; omega
  have hRrow : ∀ i : Fin n, R.row i.succ ≠ m := fun i hi => by
    change (betaDiagramOf W').largestLabel - W'.zeta i.succ.rev = _ at hi
    rw [largestLabel_betaDiagramOf] at hi
    exact hno i.succ.rev (by omega)
  have hc := crossed_coeff h hA (z := m) (by omega)
  have hd := congrArg (pderiv m) hc
  rw [Derivation.leibniz, pderiv_X, Pi.single_apply, if_neg (by omega), smul_zero, add_zero,
    smul_eq_mul, map_sum] at hd
  have hrhs : ∑ c, pderiv m (adjugate (fm R) c 0 * letterOf (X : ℕ → CohRing) ((m : ℤ) - R.col c)) =
      cohCorner D := by
    rw [Finset.sum_eq_single (Fin.last n)]
    · rw [Derivation.leibniz, pderiv_adjugate_top_of_no_row R hRn hR0 hm1 hR hRrow, smul_zero,
        add_zero, smul_eq_mul, pderiv_letterOf (by omega), hRn, sub_zero, if_pos rfl, mul_one,
        adjugate_last_top, cohCorner_rotation, ← cohCorner_eq_of_profile h]
    · intro c _ hc
      rw [Derivation.leibniz, pderiv_adjugate_top_of_no_row R hRn hR0 hm1 hR hRrow, smul_zero,
        add_zero, smul_eq_mul, pderiv_letterOf (by omega), if_neg, mul_zero]
      intro he
      apply hc
      have : R.col c = R.col (Fin.last n) := by omega
      exact R.col_strictAnti.injective this
    · simp
  rw [hrhs] at hd
  have hκ := cohCorner_ne_zero (betaDiagramOf_connected W)
  have hD0 : D.row 0 = W.xi 0 := rfl
  by_cases hcol : ∃ c, D.col c = m
  · obtain ⟨c, hc⟩ := hcol
    rw [show W.xi 0 = D.row 0 from rfl, show ((m : ℕ) : ℤ) = D.col c from hc.symm,
      keyAdj_apply] at hd
    by_cases hrow : ∀ i : Fin n, D.row i.succ ≠ m
    · rw [pderiv_adjugate_top_of_no_row D W.zeta_last (by omega) hm1
        (betaDiagramOf_connected W) hrow, mul_zero] at hd
      exact hκ hd.symm
    · push Not at hrow
      obtain ⟨i, hi⟩ := hrow
      set o : Fin n := ⟨0, hn0⟩
      have hio : o ≤ i := Fin.le_def.mpr (Nat.zero_le _)
      have hr1 : D.row o.succ = m := by
        have := D.row_strictAnti.antitone (Fin.succ_le_succ_iff.mpr hio)
        have := D.row_strictAnti (Fin.succ_pos o)
        omega
      have hcol0 : D.col 0 = m := by
        have := D.col_strictAnti.antitone (Fin.zero_le c)
        have := D.row_nonempty 0
        omega
      have hc0 : c = o.castSucc := D.col_strictAnti.injective (by rw [hc, ← hcol0]; rfl)
      have hθ := theta_pderiv_adjugate_top D W.zeta_last (by omega) hm1
        (betaDiagramOf_connected W) hn0 hr1 (by rw [← hcol0]; rfl)
      rw [hc0, hθ] at hd
      exact two_mul_ne_zero_of_ne hκ (by rw [hd])
  · push Not at hcol
    rw [keyAdj_of_col D _ (k := (m : ℤ)) hcol, map_zero, mul_zero] at hd
    exact hκ hd.symm

/-- **Column one on the first board.**  At `z = 1` the two sides of the crossed identity are
feasible boards of opposite signs. -/
theorem not_crossed_of_col_one {W W' : Profile n} (hM : W.xi 0 = W'.xi 0) (h3 : 3 ≤ W.xi 0)
    (h : W.schur = W'.schur)
    (hA : Associated (coframe (betaDiagramOf W)) (numerator (betaDiagramOf W').rotation))
    {c : Fin (n + 1)} (hc1 : W.zeta c = 1) : False := by
  set D := betaDiagramOf W
  set R := (betaDiagramOf W').rotation
  have hcl : c ≠ Fin.last n := by rintro rfl; rw [W.zeta_last] at hc1; omega
  have hcn : (c : ℕ) + 1 = n := by
    have hlt : (c : ℕ) < n := by
      have := Fin.val_lt_last hcl; simpa using this
    by_contra hne
    have h1 : c < ⟨c + 1, by omega⟩ := Fin.lt_def.mpr (by simp)
    have h2 : (⟨c + 1, by omega⟩ : Fin (n + 1)) < Fin.last n := Fin.lt_def.mpr (by simp; omega)
    have := W.zeta_strictAnti h1
    have := W.zeta_strictAnti h2
    rw [W.zeta_last] at *
    omega
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hc := crossed_coeff h hA (z := 1) (by omega)
  rw [Nat.cast_one, show W.xi 0 = D.row 0 from rfl, show (1 : ℤ) = D.col c from hc1.symm,
    keyAdj_apply, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, letterBoard_submatrix,
    show (D.col c : ℤ) = 1 from hc1, sum_adjugate_eq_det] at hc
  have hp := congrArg SkewCoframeRigidity.Unshifted.physBack hc
  simp only [map_mul, map_pow, map_neg, map_one, physBack_theta, one_mul,
    physBack_det_letterBoard, Fin.val_zero, zero_add] at hp
  -- the two boards
  set u1 : Fin (k + 1) → ℤ := fun i => D.row i.succ
  set v1 : Fin (k + 1) → ℤ := fun i => D.col (c.succAbove i)
  set u2 : Fin (k + 1 + 1) → ℤ := Fin.snoc (fun i : Fin (k + 1) => R.row i.succ) 1
  have hu1 : StrictAnti u1 := D.row_strictAnti.comp_strictMono (Fin.strictMono_succ)
  have hv1 : StrictAnti v1 := D.col_strictAnti.comp_strictMono (Fin.strictMono_succAbove c)
  have hf1 : ∀ i, v1 i ≤ u1 i := fun i => by
    change D.col (c.succAbove i) ≤ D.row i.succ
    by_cases hi : i.castSucc < c
    · rw [Fin.succAbove_of_castSucc_lt _ _ hi]
      exact (betaDiagramOf_connected W).2 i.castSucc (by simp; omega)
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hi)]
      exact (D.row_nonempty _).le
  have hB1 := betaBoard_det_ne_zero u1 v1 hu1 hv1 hf1
  have hsign : ((-1 : CompleteRing) ^ (c : ℕ)) * (-1) ^ (k + 1) = -1 := by
    rw [← pow_add, show (c : ℕ) + (k + 1) = 2 * (c : ℕ) + 1 by omega, pow_succ,
      pow_mul]; simp
  have hneg : (betaBoard u1 v1).det = -(betaBoard u2 R.col).det := by
    have hsq : ((-1 : CompleteRing) ^ (c : ℕ)) * (-1) ^ (c : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (-1 : CompleteRing) ^ (c : ℕ) * hp + (betaBoard u2 R.col).det * hsign -
      (betaBoard u1 v1).det * hsq
  have hRlast : 1 ≤ R.row (Fin.last (k + 1)) := by
    have := R.row_nonempty (Fin.last (k + 1))
    rw [BetaDiagram.rotation_col_last _ W'.zeta_last] at this
    omega
  rcases eq_or_lt_of_le hRlast with he | hgt
  · have h0 : (betaBoard u2 R.col).det = 0 := by
      apply det_zero_of_row_eq (i := (Fin.last k).castSucc) (j := Fin.last (k + 1))
        (Fin.castSucc_lt_last _).ne
      funext j
      simp only [betaBoard, Matrix.of_apply, u2, Fin.snoc_castSucc, Fin.snoc_last]
      rw [show (Fin.last k).succ = Fin.last (k + 1) from rfl, ← he]
    rw [h0, neg_zero] at hneg
    exact hB1 hneg
  · have hu2 : StrictAnti u2 := by
      rw [Fin.strictAnti_iff_succ_lt]
      intro i
      cases i using Fin.lastCases with
      | last =>
        simp only [u2, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
        exact hgt
      | cast i =>
        rw [Fin.succ_castSucc]
        simp only [u2, Fin.snoc_castSucc]
        exact R.row_strictAnti (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_succ (i := i)))
    have hf2 : ∀ i, R.col i ≤ u2 i := fun i => by
      cases i using Fin.lastCases with
      | last =>
        simp only [u2, Fin.snoc_last]
        rw [BetaDiagram.rotation_col_last _ W'.zeta_last]; omega
      | cast i =>
        simp only [u2, Fin.snoc_castSucc]
        exact (betaDiagramOf_connected W').rotation.2 i.castSucc (by simp; omega)
    exact betaBoard_det_ne_neg hu1 hv1 hf1 hu2 R.col_strictAnti hf2 hneg

/-- **`ph:all-J`.** -/
theorem allJStatement : AllJStatement := by
  intro n n' V V' hM h3 h hne
  obtain rfl := rows_eq_of_schur_eq h
  by_contra hall
  push Not at hall
  obtain ⟨hn0, hA, hA'⟩ := crossed_of_allJ_dvd hM h hne hall
  by_cases hcol : ∃ c, V.zeta c = 1
  · obtain ⟨c, hc⟩ := hcol
    exact not_crossed_of_col_one hM h3 h hA hc
  · push Not at hcol
    exact not_crossed_of_no_col_one hM.symm (by omega) h.symm hn0 hA' hcol

end Exclusion

end SkewRibbonRecognition.Endpoints
