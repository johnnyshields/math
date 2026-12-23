-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineNegative.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineNegative.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineNegative.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDecks
import SkewRibbonRecognition.Comparison.JacobiCurrent
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The negative groups of a line finer from the row-inflated splice

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`, the case `g = 1`): "Expansion of the rectangular
splice in `ph:rectangular-splice`, followed by the original Jacobi adjugate identity, gives
`rt:line-negative-deck` [...].  Its residue `Q + v` is different from `v mod r`.  These distinct
raw letters are therefore algebraically independent over the whole source alphabet.  The
row-companion equality implies equality of every `W_k`."

For a profile `P` of the coarse diagram `V` and a row shift `s = (r, v)`, the row-inflated profile
`P.lift s` has flags `r X + v`, `r Y`, and its global scalar `𝒢_Q` is the splice sum
`∑ ℓ_x R_y h_{Q+x-y}` of `ph:rectangular-splice`.

* `pairDeck_eq`: the original Jacobi adjugate identity, summed over a label:
  `∑_{x - y = q} ℓ_x R_y = c C_q - e D_q`.  It is the `(j, i)` entry of the differentiated
  identity `adj J · J = e` along the corner letter `h_M` (`det_smul_map_adjugate`), together with
  `∂_{h_M} C_q = D_q` (`dh_deckC`).
* `dh_globalScalar_lift`: differentiating `𝒢_Q` of the inflated profile along the raw letter
  `h_{Q+v+rq}` extracts the inflated label-`q` pair sum, since no entry of the inflated
  Jacobi--Trudi matrix carries a letter of residue `Q + v`.
* `map_pairSum_lift`: in `Λ[h_v⁻¹]` the inflated pair sum is `h_v^{2m-2}` times the image of the
  coarse pair sum under `h_j ↦ h_{rj+v} / h_v`, an injective map (`substAway_injective`).
* `groups_eq_of_globalScalar_lift`: equal inflated global scalars give equal groups
  `W_q = c C_q - e D_q` at every label.

**Differs from the paper's route.**  The coefficient of each restored raw letter is read off by the
partial derivative in that letter rather than by expanding the sum over all labels and comparing
coefficients; no label needs to be handled separately, and the nonnegative labels need no Euler
identity at this step.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Matrix MvPolynomial SkewRibbonRecognition.Comparison

namespace LineTail

/-! ### Derivations of adjugate entries -/

section Deriv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A derivation killing every entry kills the determinant. -/
theorem dh_det_eq_zero (k : ℕ+) (M : Matrix ι ι Lambda) (h : ∀ a b, dh k (M a b) = 0) :
    dh k M.det = 0 := by
  rw [derivation_det_eq_trace]
  have : M.map (dh k) = 0 := Matrix.ext fun a b => by simp [h a b]
  rw [this, Matrix.mul_zero, trace_zero]

/-- A derivation killing every entry kills every adjugate entry. -/
theorem dh_adjugate_eq_zero (k : ℕ+) (M : Matrix ι ι Lambda) (h : ∀ a b, dh k (M a b) = 0)
    (x y : ι) : dh k (adjugate M x y) = 0 := by
  rw [adjugate_apply]
  refine dh_det_eq_zero k _ fun a b => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h a b

end Deriv

variable {n k : ℕ}

theorem jt_eq_jtMatrix (P : Profile n) : jt P = jtMatrix P 0 :=
  Matrix.ext fun i j => by simp [jt, Comparison.jtMatrix]

theorem mul_single_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι Lambda)
    (a b x y : ι) : (A * (single a b 1 : Matrix ι ι Lambda) * B) x y = A x a * B b y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [single_apply]
    · intro d _ hd; simp [single_apply, Ne.symm hd]
    · simp
  · intro c _ hc; rw [Matrix.mul_apply]; simp [single_apply, Ne.symm hc]
  · simp

theorem trace_mul_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι Lambda)
    (a b : ι) : trace (A * (single a b 1 : Matrix ι ι Lambda)) = A b a := by
  rw [trace_mul_comm, trace_single_mul]; simp

/-- The derivative of `jt P` along the corner letter `h_M` is the corner unit matrix. -/
theorem jt_map_dh (P : Profile n) : (jt P).map (dh (cornerIdx P)) = single 0 (Fin.last n) 1 := by
  rw [jt_eq_jtMatrix]; exact jtMatrix_map_dh P

/-- The label-`q` pair sum `∑_{x - y = q} ℓ_x R_y` of a matrix. -/
noncomputable def pairSum (M : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda)
    (lab : Fin (n + 1) → Fin (n + 1) → ℤ) (q : ℤ) : Lambda :=
  ∑ i, ∑ j, if lab i j = q then adjugate M (Fin.last n) i * adjugate M j 0 else 0

/-- The pair sum of a profile. -/
noncomputable def pairDeck (P : Profile n) (q : ℤ) : Lambda :=
  pairSum (jt P) (fun i j => P.xi i - P.zeta j) q

/-- **The original Jacobi adjugate identity**, entrywise: `ℓ R = c adj - e ∂_{h_M} adj`. -/
theorem adj_mul_adj (P : Profile n) (i j : Fin (n + 1)) :
    adjugate (jt P) (Fin.last n) i * adjugate (jt P) j 0 =
      deckC P (P.xi 0) * adjugate (jt P) j i - P.schur * dh (cornerIdx P) (adjugate (jt P) j i) := by
  have h := congrFun (congrFun (det_smul_map_adjugate (dh (cornerIdx P)) (jt P)) j) i
  rw [jt_map_dh] at h
  have hc : dh (cornerIdx P) (jt P).det = deckC P (P.xi 0) := by
    rw [derivation_det_eq_trace, jt_map_dh, deckC_top, trace_mul_single_one]
  rw [hc] at h
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.sub_apply] at h
  rw [mul_single_mul_apply, det_jt] at h
  linear_combination h

/-- The pair sum is `c C_q - e ∂_{h_M} C_q`. -/
theorem pairDeck_eq_dh (P : Profile n) (q : ℤ) :
    pairDeck P q = deckC P (P.xi 0) * deckC P q - P.schur * dh (cornerIdx P) (deckC P q) := by
  unfold pairDeck pairSum deckC
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact adj_mul_adj P i j
  · simp

/-! ### `∂_{h_M} C_q = D_q` -/

theorem succAbove_castSucc_eq_last {j : Fin (k + 1)} (b : Fin (k + 1)) :
    (j.castSucc).succAbove b = Fin.last (k + 1) ↔ b = Fin.last k := by
  exact Fin.succAbove_eq_last_iff (Fin.castSucc_lt_last j).ne

theorem succAbove_succ_eq_zero {i : Fin (k + 1)} (a : Fin (k + 1)) :
    (i.succ).succAbove a = 0 ↔ a = 0 := by
  exact Fin.succAbove_eq_zero_iff (Fin.succ_ne_zero i)

/-- The corner letter does not occur in a cofactor deleting row `0`. -/
theorem dh_adj_zero (P : Profile (k + 1)) (j : Fin (k + 2)) :
    dh (cornerIdx P) (adjugate (jt P) j 0) = 0 := by
  rw [adjugate_fin_succ_eq_det_submatrix, Derivation.leibniz, dh_det_eq_zero]
  · simp
  · intro a b
    have := congrFun (congrFun (jt_map_dh P) (Fin.succAbove 0 a)) (j.succAbove b)
    simp only [Matrix.map_apply] at this
    rw [submatrix_apply, this, single_apply, if_neg]
    rintro ⟨h, -⟩
    exact Fin.succ_ne_zero a (by simpa using h.symm)

/-- The corner letter does not occur in a cofactor deleting the last column. -/
theorem dh_adj_last (P : Profile (k + 1)) (i : Fin (k + 2)) :
    dh (cornerIdx P) (adjugate (jt P) (Fin.last (k + 1)) i) = 0 := by
  rw [adjugate_fin_succ_eq_det_submatrix, Derivation.leibniz, dh_det_eq_zero]
  · simp
  · intro a b
    have := congrFun (congrFun (jt_map_dh P) (i.succAbove a)) ((Fin.last (k + 1)).succAbove b)
    simp only [Matrix.map_apply] at this
    rw [submatrix_apply, this, single_apply, if_neg]
    rintro ⟨-, h⟩
    exact (Fin.castSucc_lt_last b).ne (by simpa using h.symm)

/-- The derivative of an interior cofactor along the corner letter is the native cofactor. -/
theorem dh_adj_interior (P : Profile (k + 1)) (i j : Fin (k + 1)) :
    dh (cornerIdx P) (adjugate (jt P) j.castSucc i.succ) =
      (-1) ^ (k + 1) * adjugate (nativeMinor P) j i := by
  set M1 := (jt P).submatrix (i.succ).succAbove (j.castSucc).succAbove with hM1
  have hmap : M1.map (dh (cornerIdx P)) = single 0 (Fin.last k) 1 := by
    refine Matrix.ext fun a b => ?_
    have := congrFun (congrFun (jt_map_dh P) ((i.succ).succAbove a)) ((j.castSucc).succAbove b)
    simp only [Matrix.map_apply] at this ⊢
    have e1 : (0 = (i.succ).succAbove a) ↔ 0 = a := by
      rw [eq_comm, succAbove_succ_eq_zero, eq_comm]
    have e2 : (Fin.last (k + 1) = (j.castSucc).succAbove b) ↔ Fin.last k = b := by
      rw [eq_comm, succAbove_castSucc_eq_last, eq_comm]
    rw [hM1, submatrix_apply, this, single_apply, single_apply]
    exact if_congr (and_congr e1 e2) rfl rfl
  have hdet : dh (cornerIdx P) M1.det =
      (-1) ^ k * ((nativeMinor P).submatrix i.succAbove j.succAbove).det := by
    rw [derivation_det_eq_trace, hmap]
    rw [trace_mul_single_one, adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero, Fin.val_last, zero_add, Fin.succAbove_zero, Fin.succAbove_last]
    congr 2
    refine Matrix.ext fun a b => ?_
    simp [hM1, nativeMinor, Fin.succ_succAbove_succ, Fin.castSucc_succAbove_castSucc]
  rw [adjugate_fin_succ_eq_det_submatrix, Derivation.leibniz, ← hM1, hdet,
    adjugate_fin_succ_eq_det_submatrix]
  simp only [smul_eq_mul, Fin.val_succ, Fin.coe_castSucc]
  have hc : dh (cornerIdx P) ((-1 : Lambda) ^ (i.val + 1 + j.val)) = 0 := by
    have : ((-1 : Lambda) ^ (i.val + 1 + j.val)) = algebraMap ℚ Lambda ((-1) ^ (i.val + 1 + j.val)) := by
      simp
    rw [this]; exact Derivation.map_algebraMap _ _
  rw [hc]
  ring

/-- `∂_{h_M} C_q = D_q`. -/
theorem dh_deckC (P : Profile (k + 1)) (q : ℤ) : dh (cornerIdx P) (deckC P q) = deckD P q := by
  unfold deckC deckD
  simp only [map_sum, apply_ite (dh (cornerIdx P)), map_zero]
  rw [Fin.sum_univ_succ]
  simp only [dh_adj_zero, ite_self, Finset.sum_const_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp only [dh_adj_last, ite_self, add_zero, dh_adj_interior]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- **The pair sum is the group `W_q = c C_q - e D_q`.** -/
theorem pairDeck_eq (P : Profile (k + 1)) (q : ℤ) :
    pairDeck P q = deckC P (P.xi 0) * deckC P q - P.schur * deckD P q := by
  rw [pairDeck_eq_dh, dh_deckC]

/-! ### Extraction of the raw letters -/

/-- The positive letter index of a positive integer. -/
def rawIdx (N : ℤ) (h : 0 < N) : ℕ+ := ⟨N.toNat, by omega⟩

theorem rawIdx_coe (N : ℤ) (h : 0 < N) : ((rawIdx N h : ℕ+) : ℤ) = N := by
  simp [rawIdx]; omega

/-- No entry of the inflated Jacobi--Trudi matrix carries a letter of residue `Q + v`. -/
theorem dh_jt_lift (s : RowShift) (P : Profile n) {Q : ℤ} (hQ : ¬ (s.q : ℤ) ∣ Q) (l0 : ℤ)
    (hn : 0 < Q + s.w + s.q * l0) (a b : Fin (n + 1)) :
    dh (rawIdx _ hn) (jt (P.lift s) a b) = 0 := by
  simp only [jt, of_apply, dh_hh, rawIdx_coe, Profile.xi_lift, Profile.zeta_lift]
  rw [ite_eq_right_iff]
  intro h
  exact absurd ⟨P.xi a - P.zeta b - l0, by linarith⟩ hQ

theorem globalScalar_eq_sum (P : Profile n) (Q : ℤ) :
    globalScalar P Q = ∑ i, ∑ j, adjugate (jt P) (Fin.last n) i *
      Comparison.jtMatrix P Q i j * adjugate (jt P) j 0 := by
  unfold globalScalar
  rw [← jt_eq_jtMatrix]
  simp only [mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- **Coefficient extraction.**  The derivative of the inflated global scalar along the raw letter
`h_{Q+v+rq}` is the inflated label-`q` pair sum. -/
theorem dh_globalScalar_lift (s : RowShift) (P : Profile n) {Q : ℤ} (hQ : ¬ (s.q : ℤ) ∣ Q)
    (l0 : ℤ) (hn : 0 < Q + s.w + s.q * l0) :
    dh (rawIdx _ hn) (globalScalar (P.lift s) Q) =
      pairSum (jt (P.lift s)) (fun i j => P.xi i - P.zeta j) l0 := by
  have hz := dh_adjugate_eq_zero _ _ (dh_jt_lift s P hQ l0 hn)
  rw [globalScalar_eq_sum]
  unfold pairSum
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hq : (0 : ℤ) < s.q := by have := s.two_le_q; omega
  have hiff : (Q + ((s.q : ℤ) * P.xi i + s.w) - (s.q : ℤ) * P.zeta j = Q + s.w + s.q * l0) ↔
      P.xi i - P.zeta j = l0 := by
    constructor
    · intro h
      have : (s.q : ℤ) * (P.xi i - P.zeta j) = s.q * l0 := by linarith
      exact mul_left_cancel₀ hq.ne' this
    · intro h; rw [← h]; ring
  have hK : dh (rawIdx _ hn) (Comparison.jtMatrix (P.lift s) Q i j) =
      if P.xi i - P.zeta j = l0 then 1 else 0 := by
    simp only [Comparison.jtMatrix, of_apply, dh_hh, rawIdx_coe, Profile.xi_lift,
      Profile.zeta_lift]
    exact if_congr hiff rfl rfl
  rw [Derivation.leibniz, Derivation.leibniz, hz, hz, hK]
  split_ifs <;> simp [mul_comm]

/-! ### The substitution `h_j ↦ h_{rj+v} / h_v` -/

section Subst

variable (s : RowShift)

/-- The letter `h_v`. -/
noncomputable def hv : Lambda := hh s.w

/-- `Λ[h_v⁻¹]`. -/
abbrev AwayV := Localization.Away (hv s)

/-- The index `rj + v` of a positive letter. -/
def liftIdx (j : ℕ+) : ℕ+ := ⟨s.q * j + s.w, by have := j.pos; have := s.two_le_q; positivity⟩

theorem liftIdx_coe (j : ℕ+) : ((liftIdx s j : ℕ+) : ℤ) = s.q * j + s.w := by simp [liftIdx]

theorem liftIdx_injective : Function.Injective (liftIdx s) := by
  intro a b h
  have h' := congrArg (fun x : ℕ+ => (x : ℕ)) h
  simp only [liftIdx, PNat.mk_coe] at h'
  have hq : 0 < s.q := by have := s.two_le_q; omega
  exact PNat.eq (Nat.eq_of_mul_eq_mul_left hq (by omega))

/-- The substitution `h_j ↦ h_{rj+v} / h_v`. -/
noncomputable def substAway : Lambda →ₐ[ℚ] AwayV s :=
  aeval fun j => algebraMap Lambda (AwayV s) (X (liftIdx s j)) *
    IsLocalization.Away.invSelf (S := AwayV s) (hv s)

/-- `h_{rl+v} = h_v · φ(h_l)` for every integer `l`. -/
theorem algebraMap_hh_lift (l : ℤ) :
    algebraMap Lambda (AwayV s) (hh (s.q * l + s.w)) =
      algebraMap Lambda (AwayV s) (hv s) * substAway s (hh l) := by
  have hq : (2 : ℤ) ≤ s.q := by exact_mod_cast s.two_le_q
  have hw : (s.w : ℤ) < s.q := by exact_mod_cast s.w_lt_q
  rcases lt_trichotomy l 0 with hl | rfl | hl
  · have h1 : (s.q : ℤ) * l + s.w < 0 := by nlinarith
    rw [hh_of_neg h1, hh_of_neg hl]; simp
  · simp [hh_zero, hv]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ+, l = (j : ℤ) := ⟨⟨l.toNat, by omega⟩, by simp; omega⟩
    rw [← liftIdx_coe, hh_pnat, hh_pnat, substAway, aeval_X, ← mul_assoc,
      mul_comm (algebraMap Lambda (AwayV s) (hv s)), mul_assoc, IsLocalization.Away.mul_invSelf,
      mul_one]

/-- The evaluation `h_v ↦ 1`. -/
noncomputable def evV : Lambda →+* Lambda :=
  (aeval fun j : ℕ+ => if (j : ℕ) = s.w then (1 : Lambda) else X j).toRingHom

theorem evV_hv : evV s (hv s) = 1 := by
  unfold hv
  by_cases hw : s.w = 0
  · rw [hw]; simp [hh_zero]
  · obtain ⟨w', hw'⟩ : ∃ w' : ℕ+, ((w' : ℕ+) : ℤ) = s.w := ⟨⟨s.w, Nat.pos_of_ne_zero hw⟩, rfl⟩
    rw [← hw', hh_pnat]
    have : ((w' : ℕ+) : ℕ) = s.w := by exact_mod_cast hw'
    simp [evV, this]

theorem isUnit_evV : IsUnit (evV s (hv s)) := by rw [evV_hv]; exact isUnit_one

/-- The evaluation `h_v ↦ 1` on `Λ[h_v⁻¹]`. -/
noncomputable def evAway : AwayV s →+* Lambda :=
  IsLocalization.Away.lift (S := AwayV s) (hv s) (isUnit_evV s)

theorem evAway_invSelf : evAway s (IsLocalization.Away.invSelf (S := AwayV s) (hv s)) = 1 := by
  have h1 := congrArg (evAway s) (IsLocalization.Away.mul_invSelf (S := AwayV s) (hv s))
  rw [map_mul, evAway, IsLocalization.Away.lift_eq, evV_hv, one_mul, map_one] at h1
  exact h1

theorem substAway_injective : Function.Injective (substAway s) := by
  have hcomp : (evAway s).comp (substAway s).toRingHom = (rename (liftIdx s)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        IsScalarTower.algebraMap_apply ℚ Lambda (AwayV s), evAway, IsLocalization.Away.lift_eq]
      simp [evV, MvPolynomial.algebraMap_eq]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, substAway,
        aeval_X, map_mul, rename_X]
      rw [evAway_invSelf, mul_one, evAway, IsLocalization.Away.lift_eq]
      have hne : ((liftIdx s j : ℕ+) : ℕ) ≠ s.w := by
        simp only [liftIdx, PNat.mk_coe]; have := j.pos; have := s.two_le_q; nlinarith
      simp [evV, hne]
  intro a b h
  apply rename_injective _ (liftIdx_injective s)
  have := congrArg (evAway s) h
  have ha := congrFun (congrArg DFunLike.coe hcomp) a
  have hb := congrFun (congrArg DFunLike.coe hcomp) b
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at ha hb
  rw [← ha, ← hb, this]

/-- The inflated Jacobi--Trudi matrix is `h_v` times the substituted one. -/
theorem map_jt_lift (P : Profile n) :
    (jt (P.lift s)).map (algebraMap Lambda (AwayV s)) =
      algebraMap Lambda (AwayV s) (hv s) • (jt P).map (substAway s) := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.map_apply, jt, of_apply, Profile.xi_lift, Profile.zeta_lift,
    Matrix.smul_apply, smul_eq_mul]
  rw [← algebraMap_hh_lift]
  congr 2; ring

theorem map_adjugate_jt_lift (P : Profile n) (x y : Fin (n + 1)) :
    algebraMap Lambda (AwayV s) (adjugate (jt (P.lift s)) x y) =
      algebraMap Lambda (AwayV s) (hv s) ^ n * substAway s (adjugate (jt P) x y) := by
  have h1 := congrFun (congrFun (RingHom.map_adjugate (algebraMap Lambda (AwayV s))
    (jt (P.lift s))) x) y
  have h2 := congrFun (congrFun (AlgHom.map_adjugate (substAway s) (jt P)) x) y
  simp only [RingHom.mapMatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply] at h1 h2
  rw [h1, map_jt_lift, adjugate_smul, Fintype.card_fin, Nat.add_sub_cancel, Matrix.smul_apply,
    smul_eq_mul, ← h2]

theorem map_pairSum_lift (P : Profile n) (q : ℤ) :
    algebraMap Lambda (AwayV s) (pairSum (jt (P.lift s)) (fun i j => P.xi i - P.zeta j) q) =
      algebraMap Lambda (AwayV s) (hv s) ^ (n + n) * substAway s (pairDeck P q) := by
  unfold pairSum pairDeck pairSum
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [map_mul, map_mul, map_adjugate_jt_lift, map_adjugate_jt_lift]; ring
  · simp

end Subst

/-- **Equal inflated global scalars give equal groups** at every label `q` whose restored raw letter
`h_{Q+v+rq}` is positive. -/
theorem pairDeck_eq_of_globalScalar_lift (s : RowShift) {P P' : Profile n} {Q : ℤ}
    (hQ : ¬ (s.q : ℤ) ∣ Q) (hG : globalScalar (P.lift s) Q = globalScalar (P'.lift s) Q)
    (l0 : ℤ) (hn : 0 < Q + s.w + s.q * l0) : pairDeck P l0 = pairDeck P' l0 := by
  have h := congrArg (dh (rawIdx _ hn)) hG
  rw [dh_globalScalar_lift s P hQ l0 hn, dh_globalScalar_lift s P' hQ l0 hn] at h
  have h2 := congrArg (algebraMap Lambda (AwayV s)) h
  rw [map_pairSum_lift, map_pairSum_lift] at h2
  have hu : IsUnit (algebraMap Lambda (AwayV s) (hv s) ^ (n + n)) :=
    (IsLocalization.Away.algebraMap_isUnit (hv s)).pow _
  exact substAway_injective s (hu.mul_left_cancel h2)

/-- The groups vanish below the least label. -/
theorem pairDeck_lt (P : Profile n) {q : ℤ} (hq : q < leastLabel P) : pairDeck P q = 0 := by
  unfold pairDeck pairSum
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [ite_eq_right_iff]; intro h; have := le_label P i j; simp only at h; omega

/-- **`rt:line-negative-deck` and the independence of the restored raw letters.**  When every
restored raw letter is positive, equal inflated global scalars give equal groups
`W_q = c C_q - e D_q` at every label. -/
theorem groups_eq_of_globalScalar_lift (s : RowShift) {P P' : Profile (k + 1)} {Q : ℤ}
    (hQ : ¬ (s.q : ℤ) ∣ Q) (hpos : 0 < Q + s.w + s.q * leastLabel P)
    (hpos' : 0 < Q + s.w + s.q * leastLabel P')
    (hG : globalScalar (P.lift s) Q = globalScalar (P'.lift s) Q) (q : ℤ) :
    deckC P (P.xi 0) * deckC P q - P.schur * deckD P q =
      deckC P' (P'.xi 0) * deckC P' q - P'.schur * deckD P' q := by
  rw [← pairDeck_eq, ← pairDeck_eq]
  by_cases hn : 0 < Q + s.w + s.q * q
  · exact pairDeck_eq_of_globalScalar_lift s hQ hG q hn
  · have hq : (0 : ℤ) < s.q := by have := s.two_le_q; omega
    have h1 : q < leastLabel P := by
      by_contra h; push Not at h; have := mul_le_mul_of_nonneg_left h hq.le; omega
    have h2 : q < leastLabel P' := by
      by_contra h; push Not at h; have := mul_le_mul_of_nonneg_left h hq.le; omega
    rw [pairDeck_lt P h1, pairDeck_lt P' h2]

end LineTail

end SkewRibbonRecognition
