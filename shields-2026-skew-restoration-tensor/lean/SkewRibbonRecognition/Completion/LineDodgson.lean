-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDodgson.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDodgson.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDodgson.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineTail
import SkewRibbonRecognition.Endpoints.LambdaBridge
import Shields.LinearAlgebra.Matrix.DesnanotJacobi
import SkewRibbonRecognition.Comparison.ActualSupport

/-!
# The grouped decks of a line finer and Dodgson's identity

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`, the case `g = 1`): "For an integer `q`, let `C_q`
be the sum of all signed cofactors of `J_V` at original label `q`, and let `D_q` be `ε` times the
analogous sum for `N_V` [...].  We have recovered the entire grouped source and native decks.  The
least original label `q_* = x_m - y_1` occurs uniquely, at the last-row/first-column entry.  Its two
cofactors are the genuine cross minor and, with the native sign, minus the middle minor.  Dodgson's
identity yields `s_{T₊} s_{T₋} = c C_{q_*} - e D_{q_*}` (`rt:tail-product`)."

For a profile `P` with `m ≥ 2` rows, `jt P` is its Jacobi--Trudi matrix `(h_{x_i - y_j})`,
`deckC P q` the sum of the adjugate entries at the entries of label `x_i - y_j = q`, and
`deckD P q` the same for the first-row/last-column deletion `N`, times `ε = (-1)^{m-1}`.

* `deckC_least`, `deckD_least`, `deckC_top`: the least label `q_*` and the largest label `M` occur
  once; `deckC P M = c` is the corner cofactor.
* `tail_product`: `rt:tail-product`, from `Shields.desnanot_jacobi`.
* `LineGroupedDecks`: the recovery of the entire grouped decks (`rt:line-negative-deck`,
  algebraic independence of the restored raw letters, connected primality, the positive row
  degree and the Euler identities).
* `lineFinerTail_of_decks`: `LineFinerTail`.  Equal decks fix `q_*` (the cross minor is nonzero),
  `c = C_M`, and the tail product.

**Differs from the paper's route.**  The decks are stated in the letters `h_j` of `Λ` rather than
in the substituted alphabet `f_j = h_{rj+v}/h_v`; the substitution is an injective ring map, so the
two statements are equivalent.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Matrix

namespace LineTail

variable {n : ℕ}

/-- The Jacobi--Trudi matrix `(h_{x_i - y_j})` of a profile. -/
noncomputable def jt (P : Profile n) : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
  Matrix.of fun i j => hh (P.xi i - P.zeta j)

theorem det_jt (P : Profile n) : (jt P).det = P.schur := rfl

/-- The grouped source deck `C_q`. -/
noncomputable def deckC (P : Profile n) (q : ℤ) : Lambda :=
  ∑ i, ∑ j, if P.xi i - P.zeta j = q then adjugate (jt P) j i else 0

/-- The first-row/last-column deletion `N`. -/
noncomputable def nativeMinor (P : Profile (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
  (jt P).submatrix Fin.succ Fin.castSucc

/-- The grouped native deck `D_q`, with the sign `ε = (-1)^{m-1}`. -/
noncomputable def deckD (P : Profile (n + 1)) (q : ℤ) : Lambda :=
  (-1) ^ (n + 1) *
    ∑ i, ∑ j, if P.xi i.succ - P.zeta j.castSucc = q then adjugate (nativeMinor P) j i else 0

/-- The least label `q_* = x_m - y_1`. -/
def leastLabel (P : Profile n) : ℤ := P.xi (Fin.last n) - P.zeta 0

theorem le_label (P : Profile n) (i j : Fin (n + 1)) : leastLabel P ≤ P.xi i - P.zeta j := by
  have h1 := P.xi_strictAnti.antitone (Fin.le_last i)
  have h2 := P.zeta_strictAnti.antitone (Fin.zero_le j)
  unfold leastLabel; omega

theorem label_eq_least (P : Profile n) {i j : Fin (n + 1)}
    (h : P.xi i - P.zeta j = leastLabel P) : i = Fin.last n ∧ j = 0 := by
  unfold leastLabel at h
  have h1 := P.xi_strictAnti.antitone (Fin.le_last i)
  have h2 := P.zeta_strictAnti.antitone (Fin.zero_le j)
  constructor
  · by_contra hi
    have := P.xi_strictAnti (lt_of_le_of_ne (Fin.le_last i) hi)
    omega
  · by_contra hj
    have := P.zeta_strictAnti (lt_of_le_of_ne (Fin.zero_le j) (Ne.symm hj))
    omega

theorem deckC_lt (P : Profile n) {q : ℤ} (hq : q < leastLabel P) : deckC P q = 0 := by
  unfold deckC
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have := le_label P i j
  rw [if_neg (by omega)]

theorem deckC_least (P : Profile n) :
    deckC P (leastLabel P) = adjugate (jt P) 0 (Fin.last n) := by
  unfold deckC
  rw [Finset.sum_eq_single (Fin.last n), Finset.sum_eq_single (0 : Fin (n + 1))]
  · exact if_pos rfl
  · intro j _ hj
    rw [if_neg]; intro h; exact hj (label_eq_least P h).2
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; intro h; exact hi (label_eq_least P h).1
  · simp

theorem deckC_top (P : Profile n) :
    deckC P (P.xi 0) = adjugate (jt P) (Fin.last n) 0 := by
  unfold deckC
  have key : ∀ i j : Fin (n + 1), P.xi i - P.zeta j = P.xi 0 → i = 0 ∧ j = Fin.last n := by
    intro i j h
    have h1 := P.xi_strictAnti.antitone (Fin.zero_le i)
    have h2 := P.zeta_strictAnti.antitone (Fin.le_last j)
    have hz := P.zeta_last
    constructor
    · by_contra hi
      have := P.xi_strictAnti (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi))
      omega
    · by_contra hj
      have := P.zeta_strictAnti (lt_of_le_of_ne (Fin.le_last j) hj)
      omega
  rw [Finset.sum_eq_single (0 : Fin (n + 1)), Finset.sum_eq_single (Fin.last n)]
  · rw [if_pos (by rw [P.zeta_last, sub_zero])]
  · intro j _ hj
    rw [if_neg]; intro h; exact hj (key _ _ h).2
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; intro h; exact hi (key _ _ h).1
  · simp

theorem deckD_least (P : Profile (n + 1)) :
    deckD P (leastLabel P) = (-1) ^ (n + 1) * adjugate (nativeMinor P) 0 (Fin.last n) := by
  unfold deckD
  congr 1
  have key : ∀ (i : Fin (n + 1)) (j : Fin (n + 1)),
      P.xi i.succ - P.zeta j.castSucc = leastLabel P → i = Fin.last n ∧ j = 0 := by
    intro i j h
    obtain ⟨h1, h2⟩ := label_eq_least P h
    refine ⟨?_, ?_⟩
    · apply Fin.succ_injective; rw [h1, Fin.succ_last]
    · apply Fin.castSucc_injective; rw [h2]; rfl
  rw [Finset.sum_eq_single (Fin.last n), Finset.sum_eq_single (0 : Fin (n + 1))]
  · rw [if_pos (by unfold leastLabel; rw [Fin.succ_last]; rfl)]
  · intro j _ hj
    rw [if_neg]; intro h; exact hj (key _ _ h).2
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; intro h; exact hi (key _ _ h).1
  · simp

/-! ### The cross minor is nonzero -/

/-- The beta lists of the cross minor (delete the last row and the first column). -/
def crossBeta (P : Profile (n + 1)) : SkewCofactorIndependence.BetaDiagram (n + 1) where
  row i := P.xi i.castSucc
  col j := P.zeta j.succ
  row_strictAnti := P.xi_strictAnti.comp_strictMono Fin.strictMono_castSucc
  col_strictAnti := P.zeta_strictAnti.comp_strictMono Fin.strictMono_succ
  row_nonempty i := by
    have h1 := P.zeta_strictAnti (Fin.castSucc_lt_succ (i := i))
    have h2 := P.xi_sub_zeta i.castSucc
    have h3 := P.r_pos i.castSucc
    change P.zeta i.succ < P.xi i.castSucc
    omega

theorem det_cross_ne_zero (P : Profile (n + 1)) :
    ((jt P).submatrix Fin.castSucc Fin.succ).det ≠ 0 := by
  have h := Endpoints.schurOf_lambda_ne_zero (crossBeta P)
  have e : SkewCoframeRigidity.Coframe.schurOf Comparison.lambdaLetters (crossBeta P) =
      ((jt P).submatrix Fin.castSucc Fin.succ).det := by
    unfold SkewCoframeRigidity.Coframe.schurOf
    congr 1
  rwa [e] at h

theorem deckC_least_ne_zero (P : Profile (n + 1)) : deckC P (leastLabel P) ≠ 0 := by
  rw [deckC_least, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.succAbove_zero]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (det_cross_ne_zero P)

/-- Equal source decks have the same least label. -/
theorem leastLabel_eq_of_decks {P P' : Profile (n + 1)} (h : ∀ q, deckC P q = deckC P' q) :
    leastLabel P = leastLabel P' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact deckC_least_ne_zero P (by rw [h, deckC_lt P' hlt])
  · exact deckC_least_ne_zero P' (by rw [← h, deckC_lt P hgt])

/-! ### Dodgson's identity -/

theorem tailSchur_eq_det (P : Profile (n + 1)) :
    tailSchur P = ((jt P).submatrix Fin.succ Fin.succ).det := rfl

theorem tailSchur_rotate (P : Profile (n + 1)) :
    tailSchur P.rotate = ((jt P).submatrix Fin.castSucc Fin.castSucc).det := by
  unfold tailSchur
  have e : (Matrix.of fun i j : Fin (n + 1) => hh (P.rotate.xi i.succ - P.rotate.zeta j.succ)) =
      (((jt P).submatrix Fin.castSucc Fin.castSucc).transpose).submatrix Fin.revPerm
        Fin.revPerm := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply, jt,
      Fin.revPerm_apply, Profile.xi_rotate, Profile.zeta_rotate]
    rw [Fin.rev_succ, Fin.rev_succ]
    congr 2
    exact congrArg hh (by ring)
  rw [e, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

/-- **`rt:tail-product`.**  `s_{T₊} s_{T₋} = c C_{q_*} - e D_{q_*}`, with `c = C_M`. -/
theorem tail_product (P : Profile (n + 1)) :
    tailSchur P * tailSchur P.rotate =
      deckC P (P.xi 0) * deckC P (leastLabel P) - P.schur * deckD P (leastLabel P) := by
  have dj := Shields.desnanot_jacobi (jt P)
  rw [deckC_top, deckC_least, deckD_least, tailSchur_eq_det, tailSchur_rotate, ← det_jt]
  rw [adjugate_fin_succ_eq_det_submatrix, adjugate_fin_succ_eq_det_submatrix (jt P) 0,
    adjugate_fin_succ_eq_det_submatrix (nativeMinor P)]
  simp only [Fin.succAbove_last, Fin.succAbove_zero, Fin.val_last, Fin.val_zero, add_zero,
    zero_add]
  have hmid : (nativeMinor P).submatrix Fin.castSucc Fin.succ =
      (jt P).submatrix (fun i : Fin n => i.castSucc.succ) fun j : Fin n => j.castSucc.succ := by
    ext i j
    simp only [nativeMinor, Matrix.submatrix_apply]
    congr 2
  rw [hmid]
  have hs : ((-1 : Lambda) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨n + 1, rfl⟩
  have hs' : ((-1 : Lambda) ^ (n + 1)) * (-1) ^ n = -1 := by
    rw [← pow_add, show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul]; simp
  linear_combination (-1 : Lambda) * dj - ((jt P).submatrix Fin.succ Fin.castSucc).det *
      ((jt P).submatrix Fin.castSucc Fin.succ).det * hs +
    (jt P).det *
      ((jt P).submatrix (fun i : Fin n => i.castSucc.succ)
        fun j : Fin n => j.castSucc.succ).det * hs'

end LineTail

open LineTail

/-- **`rt:line-finer`, `g = 1`: the grouped decks.**  The negative deck `rt:line-negative-deck`
(the expansion of the rectangular splice of `ph:rectangular-splice` and the Jacobi adjugate
identity), algebraic independence of the restored raw letters `h_{Q+v-rk}`, `gcd(e, c) = 1` by
connected primality, the positive row degree of `e`, and the Euler identities at label zero
recover the entire grouped source and native decks: `C_q(V) = C_q(V')` and `D_q(V) = D_q(V')` for
every label `q`. -/
def LineGroupedDecks : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (η₂ μ : MarkedInner) (V V' : Diagram),
    LineFinerSetting n F H χ ψ η₂ μ V V' → Int.gcd μ.period χ.period = 1 →
    ∀ (k : ℕ) (P P' : Profile (k + 1)), cellProfile V = ⟨k + 1, P⟩ →
      cellProfile V' = ⟨k + 1, P'⟩ →
      ∀ q, deckC P q = deckC P' q ∧ deckD P q = deckD P' q

/-- **`rt:tail-product`** from the grouped decks and Dodgson's identity. -/
theorem tailInst_of_decks {V V' : Diagram} (hV : IsConnectedSkew V) (hV' : IsConnectedSkew V')
    (hs : cellSchur V = cellSchur V') {k : ℕ} {P P' : Profile (k + 1)}
    (hP : cellProfile V = ⟨k + 1, P⟩) (hP' : cellProfile V' = ⟨k + 1, P'⟩)
    (hdk : ∀ q, deckC P q = deckC P' q ∧ deckD P q = deckD P' q) :
    tailSchur P * tailSchur P.rotate = tailSchur P' * tailSchur P'.rotate := by
  have hsP : P.schur = P'.schur := by
    rw [cellSchur_of_isConnectedSkew hV, cellSchur_of_isConnectedSkew hV', hP, hP'] at hs
    exact hs
  have hspan : P.xi 0 = P'.xi 0 := by
    have h1 := Comparison.span_eq_xi_zero hV
    have h2 := Comparison.span_eq_xi_zero hV'
    rw [hP] at h1; rw [hP'] at h2
    have := span_eq_of_cellSchur_eq hV hV' hs
    change (span V : ℤ) = P.xi 0 at h1
    change (span V' : ℤ) = P'.xi 0 at h2
    rw [← h1, ← h2, this]
  have hq := leastLabel_eq_of_decks fun q => (hdk q).1
  rw [tail_product, tail_product, hsP, hspan, hq, (hdk _).1, (hdk _).1, (hdk _).2]

/-- **`LineFinerTail`** from the grouped decks and Dodgson's identity. -/
theorem lineFinerTail_of_decks (hD : LineGroupedDecks) : LineFinerTail := by
  intro n F H χ ψ η₂ μ V V' hset hg k P P' hP hP'
  have hdk := hD n F H χ ψ η₂ μ V V' hset hg k P P' hP hP'
  obtain ⟨-, -, -, -, -, hVmin, hV'min, hs, -, -, -⟩ := hset
  exact tailInst_of_decks hVmin.1.1 hV'min.1.1 hs hP hP' hdk

/-- **`LineFinerCoarse`** from the grouped decks. -/
theorem lineFinerCoarse_of_decks (hD : LineGroupedDecks) : LineFinerCoarse :=
  lineFinerCoarse_of_tail (lineFinerTail_of_decks hD)

end SkewRibbonRecognition
