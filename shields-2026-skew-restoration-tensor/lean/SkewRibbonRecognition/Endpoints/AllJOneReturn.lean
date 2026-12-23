-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/AllJOneReturn.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/AllJOneReturn.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/AllJOneReturn.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.AllJ

/-!
# The one-return identity modulo the whole polynomial

Formalizes `shields-2026-skew-ribbon-recognition.tex`, the one-return identity
`ord:one-return-adjugate` in the proof of `ph:first-grade`, in the form the proof of `ph:all-J`
consumes: modulo the whole polynomial `e`, the adjugate of a normalized connected diagram of span
`M` is the product of its two boundaries,

  `e ∣ κ 𝒜(j, k) - 𝒜(j, 0) 𝒜(M, k)`  (`dvd_oneReturn`),

and neither boundary involves the top letter `R_M` (`pderiv_keyAdj_top`, `pderiv_keyAdj_left`).
A polynomial free of `R_M` and divisible by `e` vanishes (`eq_zero_of_dvd_of_pderiv`), because
`∂_{R_M} e = κ` is prime to `e`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Finset Matrix MvPolynomial

variable {n : ℕ} (D : BetaDiagram (n + 1))

/-- The coherent Jacobi-Trudi matrix. -/
noncomputable abbrev fm {N : ℕ} (D : BetaDiagram N) : Matrix (Fin N) (Fin N) CohRing :=
  fullMatrixOf (X : ℕ → CohRing) D

/-! ### The one-return identity -/

theorem properMatrix_entry (i j : Fin n) :
    properMatrixOf (X : ℕ → CohRing) D i j = (fm D) i.succ j.castSucc := rfl

theorem topVec_entry (i : Fin n) :
    topVecOf (X : ℕ → CohRing) D i = (fm D) i.succ (Fin.last n) := rfl

theorem cohCorner_eq_det :
    cohCorner D = (-1) ^ n * (properMatrixOf (X : ℕ → CohRing) D).det := rfl

/-- The columns of the adjugate below the top: `T u_r = e δ_r - 𝒜(last, r) top`. -/
theorem properMatrix_mulVec_adjCol (r : Fin (n + 1)) (i : Fin n) :
    (properMatrixOf (X : ℕ → CohRing) D *ᵥ fun c => adjugate (fm D) c.castSucc r) i =
      cohSchur D * (if i.succ = r then 1 else 0) -
        adjugate (fm D) (Fin.last n) r * topVecOf (X : ℕ → CohRing) D i := by
  have h := congrFun (congrFun (mul_adjugate (fm D)) i.succ) r
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.smul_apply, Matrix.one_apply] at h
  rw [Matrix.mulVec, dotProduct, show cohSchur D = (fm D).det from rfl]
  simp only [properMatrix_entry, topVec_entry, smul_eq_mul] at h ⊢
  rw [← h]
  ring

/-- **The one-return identity at the adjugate.** -/
theorem dvd_adjugate_oneReturn (hD : D.Connected) (c : Fin n) (r : Fin (n + 1)) :
    cohSchur D ∣ cohCorner D * adjugate (fm D) c.castSucc r -
      adjugate (fm D) (Fin.last n) r * adjugate (fm D) c.castSucc 0 := by
  set T := properMatrixOf (X : ℕ → CohRing) D
  set κ := cohCorner D
  set w : Fin n → CohRing := fun c => κ * adjugate (fm D) c.castSucc r -
    adjugate (fm D) (Fin.last n) r * adjugate (fm D) c.castSucc 0 with hw
  have hκ0 : adjugate (fm D) (Fin.last n) 0 = κ := adjugate_last_top D
  have hTw : T *ᵥ w = fun i => cohSchur D * κ * (if i.succ = r then 1 else 0) := by
    funext i
    have h1 := properMatrix_mulVec_adjCol D r i
    have h2 := properMatrix_mulVec_adjCol D 0 i
    rw [if_neg (Fin.succ_ne_zero i), hκ0] at h2
    have e : w = κ • (fun c => adjugate (fm D) c.castSucc r) -
        adjugate (fm D) (Fin.last n) r • (fun c => adjugate (fm D) c.castSucc 0) := by
      funext c; simp [hw]
    rw [e, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    change κ * (T *ᵥ _) i - _ * (T *ᵥ _) i = _
    rw [h1, h2]
    ring
  have hadj := congrArg (adjugate T *ᵥ ·) hTw
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    at hadj
  have hc := congrFun hadj c
  simp only [Pi.smul_apply, smul_eq_mul] at hc
  -- `det T = ± κ`, and `κ ≠ 0`
  have hκ : κ ≠ 0 := cohCorner_ne_zero hD
  have hdet : T.det = (-1) ^ n * κ := by
    change T.det = (-1) ^ n * ((-1) ^ n * T.det)
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  rw [hdet] at hc
  refine ⟨(-1) ^ n * (adjugate T *ᵥ fun i => if i.succ = r then 1 else 0) c, ?_⟩
  have hv : (adjugate T *ᵥ fun i => cohSchur D * κ * (if i.succ = r then 1 else 0)) c =
      cohSchur D * κ * (adjugate T *ᵥ fun i => if i.succ = r then 1 else 0) c := by
    rw [show (fun i : Fin n => cohSchur D * κ * (if i.succ = r then (1 : CohRing) else 0)) =
      (cohSchur D * κ) • fun i => if i.succ = r then 1 else 0 from by funext; simp,
      Matrix.mulVec_smul]; rfl
  rw [hv] at hc
  have h2 : κ * w c = κ * ((-1) ^ n * (cohSchur D *
      (adjugate T *ᵥ fun i => if i.succ = r then 1 else 0) c)) := by
    have hsq : ((-1 : CohRing) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    calc κ * w c = ((-1) ^ n * (-1) ^ n) * (κ * w c) := by rw [hsq, one_mul]
      _ = (-1) ^ n * ((-1) ^ n * κ * w c) := by ring
      _ = _ := by rw [hc]; ring
  have := mul_left_cancel₀ hκ h2
  change w c = _
  rw [this]; ring

variable (hn : D.col (Fin.last n) = 0)
include hn

/-- **The one-return identity modulo `e`.**  `e ∣ κ 𝒜(j, k) - 𝒜(j, 0) 𝒜(M, k)`. -/
theorem dvd_oneReturn (hD : D.Connected) (j k : ℤ) :
    cohSchur D ∣ cohCorner D * keyAdj D j k - keyAdj D j 0 * keyAdj D (D.row 0) k := by
  by_cases hj : ∃ r, D.row r = j
  · obtain ⟨r, rfl⟩ := hj
    by_cases hk : ∃ c, D.col c = k
    · obtain ⟨c, rfl⟩ := hk
      rw [keyAdj_apply, ← hn, keyAdj_apply, keyAdj_apply]
      cases c using Fin.lastCases with
      | last => rw [adjugate_last_top, mul_comm, sub_self]; exact dvd_zero _
      | cast c => exact dvd_adjugate_oneReturn D hD c r
    · push Not at hk
      rw [keyAdj_of_col D _ hk, keyAdj_of_col D _ hk]; simp
  · push Not at hj
    rw [keyAdj_of_row D hj, keyAdj_of_row D hj]; simp

/-! ### The top letter -/

theorem top_pos : 0 < D.row 0 := by
  have := D.row_nonempty 0
  have := D.col_strictAnti.antitone (Fin.le_last (0 : Fin (n + 1)))
  omega

/-- The only entry of index `M` is the corner `(0, last)`. -/
theorem pderiv_fullMatrix (r c : Fin (n + 1)) :
    pderiv (D.row 0).toNat (fm D r c) = if r = 0 ∧ c = Fin.last n then 1 else 0 := by
  have hpos := top_pos D hn
  change pderiv _ (letterOf X (D.row r - D.col c)) = _
  rw [pderiv_letterOf (by omega)]
  have h1 : D.row r ≤ D.row 0 := D.row_strictAnti.antitone (Fin.zero_le r)
  have h2 : 0 ≤ D.col c := by rw [← hn]; exact D.col_strictAnti.antitone (Fin.le_last c)
  by_cases h : r = 0 ∧ c = Fin.last n
  · obtain ⟨rfl, rfl⟩ := h; rw [if_pos (by rw [hn]; omega), if_pos ⟨rfl, rfl⟩]
  · rw [if_neg h, if_neg]
    intro he
    apply h
    have e1 : D.row r = D.row 0 := by omega
    have e2 : D.col c = D.col (Fin.last n) := by omega
    exact ⟨D.row_strictAnti.injective e1, D.col_strictAnti.injective e2⟩

theorem pderiv_cohSchur_top :
    pderiv (D.row 0).toNat (cohSchur D) = cohCorner D := by
  change pderiv _ (fm D).det = _
  rw [pderiv_det, Finset.sum_eq_single 0, Finset.sum_eq_single (Fin.last n)]
  · rw [pderiv_fullMatrix D hn, if_pos ⟨rfl, rfl⟩, mul_one, adjugate_last_top]
  · intro c _ hc; rw [pderiv_fullMatrix D hn, if_neg (fun h => hc h.2), mul_zero]
  · simp
  · intro r _ hr
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [pderiv_fullMatrix D hn, if_neg (fun h => hr h.1), mul_zero]
  · simp

/-- The derivative of the adjugate in the top letter, entrywise. -/
theorem pderiv_adjugate_entry (c r : Fin (n + 1)) :
    adjugate (fm D) c 0 * adjugate (fm D) (Fin.last n) r + cohSchur D * pderiv (D.row 0).toNat
      (adjugate (fm D) c r) = cohCorner D * adjugate (fm D) c r := by
  have h := congrFun (congrFun (pderiv_adjugate (D.row 0).toNat (fm D)) c) r
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Matrix.mul_apply, pderiv_fullMatrix D hn] at h
  have hs : ∑ x, (∑ y, adjugate (fm D) c y *
      (if y = 0 ∧ x = Fin.last n then (1 : CohRing) else 0)) *
        adjugate (fm D) x r =
      adjugate (fm D) c 0 *
        adjugate (fm D) (Fin.last n) r := by
    rw [Finset.sum_eq_single (Fin.last n)]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro r' _ hr'; simp [hr']
      · simp
    · intro c' _ hc'
      rw [Finset.sum_eq_zero fun r' _ => by simp [hc'], zero_mul]
    · simp
  rw [hs] at h
  have hpd := pderiv_cohSchur_top D hn
  change pderiv _ (fm D).det = _ at hpd
  rw [hpd] at h
  exact h

theorem pderiv_adjugate_top (c : Fin (n + 1)) :
    pderiv (D.row 0).toNat (adjugate (fm D) c 0) = 0 := by
  have h := pderiv_adjugate_entry D hn c 0
  rw [adjugate_last_top] at h
  have : cohSchur D * pderiv (D.row 0).toNat (adjugate (fm D) c 0) = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left (cohSchur_ne_zero D)

theorem pderiv_adjugate_left (r : Fin (n + 1)) :
    pderiv (D.row 0).toNat (adjugate (fm D) (Fin.last n) r) = 0 := by
  have h := pderiv_adjugate_entry D hn (Fin.last n) r
  rw [adjugate_last_top] at h
  have : cohSchur D * pderiv (D.row 0).toNat (adjugate (fm D) (Fin.last n) r) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp this).resolve_left (cohSchur_ne_zero D)

theorem pderiv_keyAdj_top (k : ℤ) :
    pderiv (D.row 0).toNat (keyAdj D (D.row 0) k) = 0 := by
  by_cases hk : ∃ c, D.col c = k
  · obtain ⟨c, rfl⟩ := hk; rw [keyAdj_apply]; exact pderiv_adjugate_top D hn c
  · push Not at hk; rw [keyAdj_of_col D _ hk, map_zero]

theorem pderiv_keyAdj_left (j : ℤ) :
    pderiv (D.row 0).toNat (keyAdj D j 0) = 0 := by
  by_cases hj : ∃ r, D.row r = j
  · obtain ⟨r, rfl⟩ := hj; rw [← hn, keyAdj_apply]; exact pderiv_adjugate_left D hn r
  · push Not at hj; rw [keyAdj_of_row D hj, map_zero]

omit hn in
/-- **A polynomial free of the top letter and divisible by `e` vanishes.** -/
theorem eq_zero_of_dvd_of_pderiv (hD : D.Connected) (hn : D.col (Fin.last n) = 0) {W : CohRing}
    (hW : pderiv (D.row 0).toNat W = 0) (hdvd : cohSchur D ∣ W) : W = 0 := by
  set e := cohSchur D
  set d : Derivation ℚ CohRing CohRing := pderiv (D.row 0).toNat
  have hprime : Prime e := (cohSchur_irreducible D hD).prime
  have hκ : ¬ e ∣ cohCorner D := fun h =>
    (cohSchur_irreducible D hD).not_isUnit ((cohSchur_isRelPrime_cohCorner D hD) dvd_rfl h)
  have hde : d e = cohCorner D := pderiv_cohSchur_top D hn
  have key : ∀ k : ℕ, e ^ (k + 1) ∣ W := by
    intro k
    induction k with
    | zero => simpa using hdvd
    | succ k ih =>
      obtain ⟨h, rfl⟩ := ih
      have hd : d (e ^ (k + 1) * h) = 0 := hW
      rw [Derivation.leibniz, Derivation.leibniz_pow, hde, smul_eq_mul, smul_eq_mul,
        nsmul_eq_mul, Nat.add_sub_cancel] at hd
      have h1 : e ^ k * (((k + 1 : ℕ) : CohRing) * cohCorner D * h + e * d h) = 0 := by
        linear_combination hd
      have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (cohSchur_ne_zero D))
      have h3 : e ∣ ((k + 1 : ℕ) : CohRing) * cohCorner D * h :=
        ⟨-d h, by linear_combination h2⟩
      have hk : ¬ e ∣ ((k + 1 : ℕ) : CohRing) := by
        intro h4
        apply hprime.not_isUnit
        refine isUnit_of_dvd_unit h4 ?_
        rw [show ((k + 1 : ℕ) : CohRing) = C ((k + 1 : ℕ) : ℚ) by simp]
        exact (Ne.isUnit (by positivity : ((k + 1 : ℕ) : ℚ) ≠ 0)).map C
      rcases hprime.dvd_or_dvd h3 with h4 | h4
      · rcases hprime.dvd_or_dvd h4 with h5 | h5
        · exact absurd h5 hk
        · exact absurd h5 hκ
      · obtain ⟨g, rfl⟩ := h4
        exact ⟨g, by ring⟩
  by_contra hW0
  have hdeg := totalDegree_le_of_dvd_of_isDomain (key W.totalDegree) hW0
  have he : e.totalDegree = n + 1 := (cohSchur_homogeneous D).totalDegree (cohSchur_ne_zero D)
  have hpow : (e ^ (W.totalDegree + 1)).totalDegree = (W.totalDegree + 1) * (n + 1) := by
    rw [((cohSchur_homogeneous D).pow _).totalDegree (pow_ne_zero _ (cohSchur_ne_zero D)),
      mul_comm]
  rw [hpow] at hdeg
  nlinarith

end SkewRibbonRecognition.Endpoints
