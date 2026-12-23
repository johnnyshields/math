-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckNegC.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckNegC.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckNegC.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineTail
import SkewRibbonRecognition.Completion.LineDecks

/-!
# Coarse reduction from the grouped source deck alone

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, the paragraph beginning
"Suppose now that all `K_a = 0`": the complete grouped cofactors `C_q(V)` agree at every negative
label, they are `∂_{R_q} e` at a positive label and Euler's identity fixes the label zero, so the
entire grouped deck agrees.  The least index `q_*` and `C_{q_*}` are then common, so are
`c = ∂_{R_M} e` and `∂_{R_M} C_{q_*}`, and `rt:tail-product` gives
`s_{T₊} s_{T₋} = c C_{q_*} - e ∂_{R_M} C_{q_*}`.  Connected primality and boundary
reconstruction then give `V' = V` or `V' = V*`.

* `deckD_least_eq_pderiv`: the native deck at `q_*` is `∂_M C_{q_*}`.
* `deckC_eq_of_negative`: equal functions and spans and equal negative decks give equal source
  decks at every label.
* `tail_product_eq_of_negative`: the products `s_{T₊} s_{T₋}` of two such profiles agree.
* `coarse_of_negativeDeck`: `V' = V` or `V' = V*`, up to translation.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Matrix MvPolynomial

namespace LineTail

variable {n : ℕ}

/-- Among the entries of the cross minor, only the top-right one has label `M = x_1`. -/
theorem pderiv_cross_entry (P : Profile (n + 1)) (M : ℕ+) (hM : (M : ℤ) = P.xi 0)
    (i j : Fin (n + 1)) :
    pderiv M (((jt P).submatrix Fin.castSucc Fin.succ) i j) =
      if i = 0 ∧ j = Fin.last n then 1 else 0 := by
  simp only [Matrix.submatrix_apply, jt, Matrix.of_apply, pderiv_hh, hM]
  have hz := P.zeta_last
  have hxa := P.xi_strictAnti.antitone (Fin.zero_le i.castSucc)
  have hzj := P.zeta_strictAnti.antitone (Fin.le_last j.succ)
  have hzn := P.zeta_nonneg j.succ
  by_cases h : i = 0 ∧ j = Fin.last n
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos (by simp [Fin.succ_last, hz]), if_pos ⟨rfl, rfl⟩]
  · rw [if_neg h, if_neg]
    intro he
    apply h
    constructor
    · by_contra hi
      have : (0 : Fin (n + 2)) < i.castSucc := by
        rw [Fin.lt_def]; simp only [Fin.val_zero, Fin.coe_castSucc]
        exact Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))
      have := P.xi_strictAnti this
      omega
    · by_contra hj
      have : j.succ < Fin.last (n + 1) := by
        rw [← Fin.succ_last]; exact Fin.succ_lt_succ_iff.mpr (lt_of_le_of_ne (Fin.le_last j) hj)
      have := P.zeta_strictAnti this
      omega

/-- **The native deck at the least label is the `h_M`-derivative of the source deck there.** -/
theorem deckD_least_eq_pderiv (P : Profile (n + 1)) (M : ℕ+) (hM : (M : ℤ) = P.xi 0) :
    deckD P (leastLabel P) = pderiv M (deckC P (leastLabel P)) := by
  set mid : Lambda := ((jt P).submatrix (fun i : Fin n => i.castSucc.succ)
    fun j : Fin n => j.castSucc.succ).det with hmid
  have hnat : (nativeMinor P).submatrix Fin.castSucc Fin.succ =
      (jt P).submatrix (fun i : Fin n => i.castSucc.succ) fun j : Fin n => j.castSucc.succ := by
    ext i j
    simp only [nativeMinor, Matrix.submatrix_apply]
    congr 2
  have hD : deckD P (leastLabel P) = (-1) ^ (n + 1) * ((-1) ^ n * mid) := by
    rw [deckD_least, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last,
      Fin.succAbove_zero]
    simp only [Fin.val_last, Fin.val_zero, add_zero]
    rw [hmid, ← hnat]
  have hcross : pderiv M ((jt P).submatrix Fin.castSucc Fin.succ).det = (-1) ^ n * mid := by
    rw [SkewRibbonPeriod.derivation_det, Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [Finset.sum_eq_single (Fin.last n)]
      · rw [pderiv_cross_entry P M hM, if_pos ⟨rfl, rfl⟩, one_mul,
          cof_eq_adjugate, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last,
          Fin.succAbove_zero]
        simp only [Fin.val_last, Fin.val_zero, zero_add]
        rw [hmid]
        congr 2
      · intro j _ hj
        rw [pderiv_cross_entry P M hM, if_neg (fun h => hj h.2), zero_mul]
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [pderiv_cross_entry P M hM, if_neg (fun h => hi h.1), zero_mul]
    · simp
  rw [deckC_least, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.succAbove_zero]
  simp only [Fin.val_last, Fin.val_zero, add_zero]
  have hp : pderiv M ((-1 : Lambda) ^ (n + 1) * ((jt P).submatrix Fin.castSucc Fin.succ).det) =
      (-1) ^ (n + 1) * pderiv M ((jt P).submatrix Fin.castSucc Fin.succ).det := by
    rw [Derivation.leibniz]
    have : pderiv M ((-1 : Lambda) ^ (n + 1)) = 0 := by
      rcases neg_one_pow_eq_or Lambda (n + 1) with h | h <;> rw [h]
      · exact Derivation.map_one_eq_zero _
      · simp [Derivation.map_neg, Derivation.map_one_eq_zero]
    rw [this]; simp
  rw [hp, hcross, hD]

/-- **The entire grouped source deck from its negative labels.**  Equal functions and spans give
equal positive labels (partial derivatives of the common determinant), the Euler identity gives
label zero, and the negative labels are the hypothesis. -/
theorem deckC_eq_of_negative {P P' : Profile (n + 1)} (hs : P.schur = P'.schur)
    (hM : P.xi 0 = P'.xi 0) (hneg : ∀ q : ℤ, q < 0 → deckC P q = deckC P' q) :
    ∀ q, deckC P q = deckC P' q := by
  have he : (jtOf P.xi P.zeta).det = (jtOf P'.xi P'.zeta).det := hs
  have hposC : ∀ q : ℕ+, deckC P q = deckC P' q := fun q => by
    rw [deckC_eq_deck, deckC_eq_deck, deck_pos, deck_pos, he]
  intro q
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · exact hneg q hq
  · have sumC : ∑ l ∈ Finset.Icc 1 (P.xi 0).toNat, hh (l : ℤ) * deck P.xi P.zeta l =
        ∑ l ∈ Finset.Icc 1 (P'.xi 0).toNat, hh (l : ℤ) * deck P'.xi P'.zeta l := by
      rw [show (P.xi 0).toNat = (P'.xi 0).toNat by rw [hM]]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl1 := (Finset.mem_Icc.1 hl).1
      have := hposC ⟨l, hl1⟩
      exact congrArg _ this
    rw [deckC_eq_deck, deckC_eq_deck, deck_zero _ _ (fun i j => label_le_top P i j),
      deck_zero _ _ (fun i j => label_le_top P' i j), he, sumC]
  · obtain ⟨q', rfl⟩ : ∃ q' : ℕ+, q = (q' : ℤ) := ⟨⟨q.toNat, by omega⟩, by simp; omega⟩
    exact hposC q'

/-- **`rt:tail-product` from the source deck alone**: the native deck at `q_*` is the
`h_M`-derivative of the source deck there, so the product of the two tail determinants is
determined by the function, the span and the source deck. -/
theorem tail_product_eq_of_negative {P P' : Profile (n + 1)} (hs : P.schur = P'.schur)
    (hM : P.xi 0 = P'.xi 0) (hneg : ∀ q : ℤ, q < 0 → deckC P q = deckC P' q) :
    tailSchur P * tailSchur P.rotate = tailSchur P' * tailSchur P'.rotate := by
  have hC := deckC_eq_of_negative hs hM hneg
  have hq := leastLabel_eq_of_decks hC
  have hM0 := P.xi_pos 0
  set Mp : ℕ+ := ⟨(P.xi 0).toNat, by omega⟩ with hMdef
  have hMv : (Mp : ℤ) = P.xi 0 := by simp [hMdef]; omega
  have hMv' : (Mp : ℤ) = P'.xi 0 := by rw [hMv, hM]
  have hD : deckD P (leastLabel P) = deckD P' (leastLabel P') := by
    rw [deckD_least_eq_pderiv P Mp hMv, deckD_least_eq_pderiv P' Mp hMv', hq, hC]
  rw [tail_product, tail_product, hD, ← hs, hM, hC, hq, hC]

end LineTail

open LineTail

/-- **The coarse statement of `ph:gradient` when every cutoff vanishes**: two connected diagrams
with common function and span whose grouped source decks agree at every negative label are equal
or rotations of one another, up to translation. -/
theorem coarse_of_negativeDeck {V V' : Diagram} (hV : IsConnectedSkew V)
    (hV' : IsConnectedSkew V') (hs : cellSchur V = cellSchur V')
    (hneg : ∀ (k : ℕ) (P P' : Profile (k + 1)), cellProfile V = ⟨k + 1, P⟩ →
      cellProfile V' = ⟨k + 1, P'⟩ → ∀ q : ℤ, q < 0 → deckC P q = deckC P' q) :
    (∃ t, V' = SkewGluing.translate t V) ∨
      ∃ t, V' = SkewGluing.translate t (SkewGluing.rotate V) := by
  refine coarse_of_tailInst hV hV' hs fun k P P' hP hP' => ?_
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
  exact tail_product_eq_of_negative hsP hspan (hneg k P P' hP hP')

end SkewRibbonRecognition
