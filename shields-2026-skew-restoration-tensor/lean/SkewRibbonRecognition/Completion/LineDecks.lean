-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDecks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDecks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDecks.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDodgson
import SkewRibbonPeriod.CellCut.DetDerivation
import SkewCoframeRigidity.RowDegree
import SkewCoframeRigidity.RowDegreeCoherent
import SkewCofactorIndependence.OrdinaryReadings

/-!
# The grouped decks of a line finer from the negative groups

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`, the case `g = 1`): "The row-companion equality
implies equality of every `W_k`.  The common coarse function fixes `e` and `c`.  As
`wt(c) < wt(e)`, connected primality gives `gcd(e, c) = 1`.  Thus `c ΔC_{-k} = e ΔD_{-k}` implies
`e ∣ ΔC_{-k}`.  [...] The positive row-degree lemma [...] gives degree `m` for `e`, whereas every
cofactor has degree at most `m - 1`.  Thus both differences vanish.  For positive `q`, the groups
are the derivatives of `e`, `c`.  For `q = 0` they are `C_0 = m e - ∑_{j>0} f_j ∂_{f_j} e`,
`D_0 = (m - 1) c - ∑_{j>0} f_j ∂_{f_j} c`.  We have recovered the entire grouped source and native
decks."

For beta lists `a`, `b` the deck `deck a b q` is the sum of the adjugate entries of
`(h_{a_i - b_j})` at the entries of label `q`.

* `deck_pos`: at a positive label the deck is the partial derivative `∂_{h_q}` of the determinant
  (`SkewRibbonPeriod.derivation_det`).
* `deck_zero`: the Euler identity at label zero.
* `deck_natDegree`: every deck has total degree at most `m - 1`.
* `LineNegativeGroups`: equality of every `W_q = c C_q - e D_q`, `q < 0` (the row companion
  `rt:line-companion`, the negative deck `rt:line-negative-deck` and the independence of the
  restored raw letters).
* `lineGroupedDecks_of_negative`: `LineGroupedDecks`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Matrix MvPolynomial

namespace LineTail

variable {m : ℕ}

/-- The Jacobi--Trudi matrix of two beta lists. -/
noncomputable def jtOf (a b : Fin m → ℤ) : Matrix (Fin m) (Fin m) Lambda :=
  Matrix.of fun i j => hh (a i - b j)

/-- The grouped deck at label `q`. -/
noncomputable def deck (a b : Fin m → ℤ) (q : ℤ) : Lambda :=
  ∑ i, ∑ j, if a i - b j = q then adjugate (jtOf a b) j i else 0

theorem cof_eq_adjugate {ι : Type*} [DecidableEq ι] [Fintype ι] (A : Matrix ι ι Lambda)
    (i j : ι) : SkewRibbonPeriod.cof A i j = adjugate A j i := by
  unfold SkewRibbonPeriod.cof
  rw [← det_transpose, ← updateRow_transpose, ← adjugate_apply, ← adjugate_transpose]
  rfl

theorem pderiv_hh (k : ℕ+) (l : ℤ) : pderiv k (hh l) = if l = (k : ℤ) then 1 else 0 := by
  rcases lt_trichotomy l 0 with hl | rfl | hl
  · rw [hh_of_neg hl, if_neg (by have := k.pos; omega)]; simp
  · rw [hh_zero, if_neg (by have := k.pos; omega)]; simp
  · obtain ⟨k', hk'⟩ : ∃ k' : ℕ+, l = (k' : ℤ) := ⟨⟨l.toNat, by omega⟩, by simp; omega⟩
    subst hk'
    rw [hh_pnat, pderiv_X, Pi.single_apply]
    by_cases h : k' = k
    · subst h; simp
    · rw [if_neg h, if_neg (fun e => h (PNat.eq (by exact_mod_cast e)))]

/-- **At a positive label the deck is a partial derivative of the determinant.** -/
theorem deck_pos (a b : Fin m → ℤ) (k : ℕ+) :
    deck a b k = pderiv k (jtOf a b).det := by
  rw [SkewRibbonPeriod.derivation_det]
  unfold deck
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [cof_eq_adjugate]
  change _ = pderiv k (hh (a i - b j)) * _
  rw [pderiv_hh]
  split_ifs <;> simp

/-- **The Euler identity at label zero.**  `C_0 = m e - ∑_{0 < q ≤ B} h_q C_q`. -/
theorem deck_zero (a b : Fin m → ℤ) {B : ℕ} (hB : ∀ i j, a i - b j ≤ B) :
    deck a b 0 = (m : Lambda) * (jtOf a b).det -
      ∑ k ∈ Finset.Icc 1 B, hh k * deck a b k := by
  have hL : ∑ i, ∑ j, jtOf a b i j * adjugate (jtOf a b) j i = (m : Lambda) * (jtOf a b).det := by
    have := congrArg Matrix.trace (mul_adjugate (jtOf a b))
    rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_comm] at this
    rw [← this]
    unfold Matrix.trace
    simp [Matrix.mul_apply]
  rw [← hL]
  have hsplit : ∀ i j, jtOf a b i j * adjugate (jtOf a b) j i =
      (if a i - b j = 0 then adjugate (jtOf a b) j i else 0) +
        ∑ k ∈ Finset.Icc 1 B, hh k * (if a i - b j = k then adjugate (jtOf a b) j i else 0) := by
    intro i j
    have hb := hB i j
    simp only [jtOf, Matrix.of_apply]
    set l := a i - b j with hl
    rcases lt_trichotomy l 0 with hneg | h0 | hpos
    · rw [hh_of_neg hneg, zero_mul, if_neg (by omega)]
      rw [Finset.sum_eq_zero fun k hk => by
        rw [if_neg (by have := (Finset.mem_Icc.1 hk).1; omega), mul_zero]]
      simp
    · rw [h0, hh_zero, one_mul, if_pos rfl]
      rw [Finset.sum_eq_zero fun k hk => by
        rw [if_neg (by have := (Finset.mem_Icc.1 hk).1; omega), mul_zero]]
      simp
    · rw [if_neg (by omega), zero_add,
        Finset.sum_eq_single_of_mem l.toNat (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]
      · rw [if_pos (by omega), show ((l.toNat : ℕ) : ℤ) = l by omega]
      · intro k _ hk
        rw [if_neg (by omega), mul_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  unfold deck
  have hT : (∑ i : Fin m, ∑ j : Fin m, ∑ k ∈ Finset.Icc 1 B,
      hh (k : ℤ) * (if a i - b j = k then adjugate (jtOf a b) j i else 0)) =
      ∑ k ∈ Finset.Icc 1 B, hh (k : ℤ) *
        ∑ i : Fin m, ∑ j : Fin m,
          (if a i - b j = k then adjugate (jtOf a b) j i else 0) := by
    simp only [Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_comm
  rw [hT]; ring

/-! ### Degrees -/

theorem totalDegree_hh_le (l : ℤ) : (hh l).totalDegree ≤ 1 := by
  rcases lt_trichotomy l 0 with hl | rfl | hl
  · rw [hh_of_neg hl]; simp
  · rw [hh_zero]; simp
  · obtain ⟨k', rfl⟩ : ∃ k' : ℕ+, l = (k' : ℤ) := ⟨⟨l.toNat, by omega⟩, by simp; omega⟩
    rw [hh_pnat, totalDegree_X]

theorem totalDegree_det_hh_le {k : ℕ} (f : Fin k → Fin k → ℤ) :
    (Matrix.of fun i j => hh (f i j)).det.totalDegree ≤ k := by
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  apply (MvPolynomial.totalDegree_smul_le (Equiv.Perm.sign σ : ℤ) _).trans
  apply (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans
  calc (∑ i, ((Matrix.of fun i j => hh (f i j)) (σ i) i).totalDegree) ≤ ∑ _ : Fin k, 1 :=
        Finset.sum_le_sum fun i _ => totalDegree_hh_le _
    _ = k := by simp

theorem totalDegree_neg_one_pow_mul_le (e : ℕ) (p : Lambda) :
    ((-1 : Lambda) ^ e * p).totalDegree ≤ p.totalDegree := by
  rcases neg_one_pow_eq_or Lambda e with h | h <;> rw [h]
  · simp
  · rw [neg_one_mul, totalDegree_neg]

theorem totalDegree_adjugate_le {k : ℕ} (a b : Fin (k + 1) → ℤ) (i j : Fin (k + 1)) :
    (adjugate (jtOf a b) i j).totalDegree ≤ k := by
  rw [adjugate_fin_succ_eq_det_submatrix]
  refine (totalDegree_neg_one_pow_mul_le _ _).trans ?_
  exact totalDegree_det_hh_le (fun x y => a (j.succAbove x) - b (i.succAbove y))

theorem totalDegree_deck_le {k : ℕ} (a b : Fin (k + 1) → ℤ) (q : ℤ) :
    (deck a b q).totalDegree ≤ k := by
  unfold deck
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  split_ifs
  · exact totalDegree_adjugate_le a b j i
  · simp

/-! ### The beta diagram of a profile -/

/-- The full beta lists of a profile, in the cofactor library. -/
def profBeta {n : ℕ} (P : Profile n) : SkewCofactorIndependence.BetaDiagram (n + 1) where
  row := P.xi
  col := P.zeta
  row_strictAnti := P.xi_strictAnti
  col_strictAnti := P.zeta_strictAnti
  row_nonempty i := by have := P.xi_sub_zeta i; have := P.r_pos i; omega

theorem profBeta_schur {n : ℕ} (P : Profile n) : (profBeta P).schur = P.schur := by
  rw [← Endpoints.schurOf_lambda]
  rfl

theorem profBeta_connected {n : ℕ} (P : Profile n) : (profBeta P).Connected := by
  refine ⟨Nat.succ_pos n, fun i hi => ?_⟩
  set j : Fin n := ⟨i.val, by omega⟩
  have e1 : (⟨i.val + 1, hi⟩ : Fin (n + 1)) = j.succ := rfl
  have e2 : i = j.castSucc := rfl
  change P.zeta i ≤ P.xi ⟨i.val + 1, hi⟩
  rw [e1, e2]
  have := P.xi_succ_sub_zeta_castSucc j
  omega

theorem profBeta_corner {n : ℕ} (P : Profile n) :
    (profBeta P).cornerPolynomial =
      ((jt P).submatrix (fun i : Fin n => i.succ) fun j : Fin n => j.castSucc).det := by
  unfold SkewCofactorIndependence.BetaDiagram.cornerPolynomial
    SkewCofactorIndependence.BetaDiagram.cornerBoard SkewCofactorIndependence.betaBoard
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, jt, Endpoints.complete_eq_hh]
  rfl

/-! ### Recovery of the grouped decks -/

section Recovery

variable {k : ℕ} {P P' : Profile (k + 1)}

theorem deckC_eq_deck (P : Profile (k + 1)) (q : ℤ) : deckC P q = deck P.xi P.zeta q := rfl

theorem deckD_eq_deck (P : Profile (k + 1)) (q : ℤ) :
    deckD P q = (-1) ^ (k + 1) *
      deck (fun i => P.xi i.succ) (fun j => P.zeta j.castSucc) q := rfl

theorem detN_eq (P : Profile (k + 1)) :
    deckC P (P.xi 0) = (-1) ^ (k + 1) * (nativeMinor P).det := by
  rw [deckC_top, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, Fin.succAbove_last,
    Fin.val_zero, Fin.val_last, zero_add]
  rfl

theorem label_le_top (P : Profile (k + 1)) (i j : Fin (k + 2)) :
    P.xi i - P.zeta j ≤ ((P.xi 0).toNat : ℤ) := by
  have h1 := P.xi_strictAnti.antitone (Fin.zero_le i)
  have h2 := P.zeta_nonneg j
  have h3 := P.xi_pos 0
  omega

/-- **The grouped decks are recovered** from the common function and span and the negative
groups. -/
theorem decks_eq (hs : P.schur = P'.schur) (hM : P.xi 0 = P'.xi 0)
    (hneg : ∀ q : ℤ, q < 0 → deckC P (P.xi 0) * deckC P q - P.schur * deckD P q =
      deckC P' (P'.xi 0) * deckC P' q - P'.schur * deckD P' q) :
    ∀ q, deckC P q = deckC P' q ∧ deckD P q = deckD P' q := by
  have he : (jtOf P.xi P.zeta).det = (jtOf P'.xi P'.zeta).det := hs
  -- positive labels of the source deck
  have hposC : ∀ q : ℕ+, deckC P q = deckC P' q := fun q => by
    rw [deckC_eq_deck, deckC_eq_deck, deck_pos, deck_pos, he]
  have hM0 := P.xi_pos 0
  set M : ℕ+ := ⟨(P.xi 0).toNat, by omega⟩ with hMdef
  have hMv : ((M : ℕ) : ℤ) = P.xi 0 := by simp [hMdef]; omega
  have hc : deckC P (P.xi 0) = deckC P' (P'.xi 0) := by
    rw [← hM, ← hMv]; exact hposC M
  have hsgn : ((-1 : Lambda) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨k + 1, rfl⟩
  have hN : (nativeMinor P).det = (nativeMinor P').det := by
    have h := hc
    rw [detN_eq, detN_eq] at h
    have := congrArg (fun x => (-1 : Lambda) ^ (k + 1) * x) h
    simp only [← mul_assoc, hsgn, one_mul] at this
    exact this
  have hposD : ∀ q : ℕ+, deckD P q = deckD P' q := fun q => by
    rw [deckD_eq_deck, deckD_eq_deck, deck_pos, deck_pos]
    exact congrArg _ (congrArg _ hN)
  have hB : (P.xi 0).toNat = (P'.xi 0).toNat := by rw [hM]
  intro q
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · -- negative labels: connected primality and the row degree
    have hW := hneg q hq
    rw [hc, hs] at hW
    set c := deckC P' (P'.xi 0)
    set e := P'.schur
    have key : c * (deckC P q - deckC P' q) = e * (deckD P q - deckD P' q) := by
      linear_combination hW
    have heB : e = (profBeta P').schur := (profBeta_schur P').symm
    have hirr : Irreducible e := by
      rw [heB]; exact SkewCofactorIndependence.BetaDiagram.schur_irreducible _
        (profBeta_connected P')
    have hcorner : ¬ e ∣ c := by
      intro hd
      apply SkewCoframeRigidity.Coframe.schur_not_dvd_cornerPolynomial (profBeta P')
        (profBeta_connected P')
      rw [← heB, profBeta_corner]
      have h1 : c = (-1) ^ (k + 1) * (nativeMinor P').det := detN_eq P'
      have : (nativeMinor P').det = (-1) ^ (k + 1) * c := by
        rw [h1, ← mul_assoc, hsgn, one_mul]
      change e ∣ (nativeMinor P').det
      rw [this]; exact Dvd.dvd.mul_left hd _
    have hdvd : e ∣ deckC P q - deckC P' q := by
      have : e ∣ c * (deckC P q - deckC P' q) := ⟨_, key⟩
      exact (hirr.prime.dvd_or_dvd this).resolve_left hcorner
    have hdeg : (deckC P q - deckC P' q).totalDegree ≤ k + 1 := by
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact totalDegree_deck_le _ _ _
      · exact totalDegree_deck_le _ _ _
    have he_deg : e.totalDegree = k + 2 := by
      rw [heB]; exact SkewCofactorIndependence.BetaDiagram.schur_totalDegree _
    have hzero : deckC P q - deckC P' q = 0 := by
      by_contra hne
      obtain ⟨g, hg⟩ := hdvd
      have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact hne hg
      have he0 : e ≠ 0 := hirr.ne_zero
      have := totalDegree_mul_of_isDomain he0 hg0
      rw [← hg] at this
      omega
    refine ⟨sub_eq_zero.mp hzero, ?_⟩
    rw [hzero, mul_zero] at key
    exact sub_eq_zero.mp ((mul_eq_zero.mp key.symm).resolve_left hirr.ne_zero)
  · -- label zero: the Euler identities
    have hbC : ∀ (Q : Profile (k + 1)) (i j : Fin (k + 2)),
        Q.xi i - Q.zeta j ≤ ((Q.xi 0).toNat : ℕ) := fun Q i j => label_le_top Q i j
    have hbD : ∀ (Q : Profile (k + 1)) (i j : Fin (k + 1)),
        Q.xi i.succ - Q.zeta j.castSucc ≤ ((Q.xi 0).toNat : ℕ) := fun Q i j =>
      label_le_top Q i.succ j.castSucc
    have sumC : ∑ l ∈ Finset.Icc 1 (P.xi 0).toNat, hh (l : ℤ) * deck P.xi P.zeta l =
        ∑ l ∈ Finset.Icc 1 (P'.xi 0).toNat, hh (l : ℤ) * deck P'.xi P'.zeta l := by
      rw [hB]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl1 := (Finset.mem_Icc.1 hl).1
      have := hposC ⟨l, hl1⟩
      exact congrArg _ this
    have sumD : ∑ l ∈ Finset.Icc 1 (P.xi 0).toNat, hh (l : ℤ) *
          deck (fun i => P.xi i.succ) (fun j => P.zeta j.castSucc) l =
        ∑ l ∈ Finset.Icc 1 (P'.xi 0).toNat, hh (l : ℤ) *
          deck (fun i => P'.xi i.succ) (fun j => P'.zeta j.castSucc) l := by
      rw [hB]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl1 := (Finset.mem_Icc.1 hl).1
      congr 1
      obtain ⟨l', hl'⟩ : ∃ l' : ℕ+, (l : ℤ) = ((l' : ℕ) : ℤ) := ⟨⟨l, hl1⟩, rfl⟩
      rw [hl', deck_pos, deck_pos]
      exact congrArg _ hN
    refine ⟨?_, ?_⟩
    · rw [deckC_eq_deck, deckC_eq_deck, deck_zero _ _ (hbC P), deck_zero _ _ (hbC P'), he, sumC]
    · rw [deckD_eq_deck, deckD_eq_deck, deck_zero _ _ (hbD P), deck_zero _ _ (hbD P'), sumD]
      congr 2
      exact congrArg _ hN
  · obtain ⟨q', rfl⟩ : ∃ q' : ℕ+, q = (q' : ℤ) := ⟨⟨q.toNat, by omega⟩, by simp; omega⟩
    exact ⟨hposC q', hposD q'⟩

end Recovery

end LineTail

open LineTail

/-- **`rt:line-finer`, `g = 1`: the negative groups.**  "Expansion of the rectangular splice in
`ph:rectangular-splice`, followed by the original Jacobi adjugate identity, gives
`rt:line-negative-deck` [...].  These distinct raw letters are therefore algebraically
independent over the whole source alphabet.  The row-companion equality implies equality of every
`W_k`": `W_q = c C_q - e D_q` agree at every negative label `q`. -/
def LineNegativeGroups : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (η₂ μ : MarkedInner) (V V' : Diagram),
    LineFinerSetting n F H χ ψ η₂ μ V V' → Int.gcd μ.period χ.period = 1 →
    ∀ (k : ℕ) (P P' : Profile (k + 1)), cellProfile V = ⟨k + 1, P⟩ →
      cellProfile V' = ⟨k + 1, P'⟩ → ∀ q : ℤ, q < 0 →
      deckC P (P.xi 0) * deckC P q - P.schur * deckD P q =
        deckC P' (P'.xi 0) * deckC P' q - P'.schur * deckD P' q

/-- The grouped decks of one pair of profiles, from its negative groups. -/
theorem decksInst_of_negative {V V' : Diagram} (hV : IsConnectedSkew V)
    (hV' : IsConnectedSkew V') (hs : cellSchur V = cellSchur V') {k : ℕ} {P P' : Profile (k + 1)}
    (hP : cellProfile V = ⟨k + 1, P⟩) (hP' : cellProfile V' = ⟨k + 1, P'⟩)
    (hneg : ∀ q : ℤ, q < 0 → deckC P (P.xi 0) * deckC P q - P.schur * deckD P q =
      deckC P' (P'.xi 0) * deckC P' q - P'.schur * deckD P' q) :
    ∀ q, deckC P q = deckC P' q ∧ deckD P q = deckD P' q := by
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
  exact decks_eq hsP hspan hneg

/-- **`LineGroupedDecks`**, from the negative groups. -/
theorem lineGroupedDecks_of_negative (hN : LineNegativeGroups) : LineGroupedDecks := by
  intro n F H χ ψ η₂ μ V V' hset hg k P P' hP hP'
  have hneg := hN n F H χ ψ η₂ μ V V' hset hg k P P' hP hP'
  obtain ⟨-, -, -, -, -, hVmin, hV'min, hs, -, -, -⟩ := hset
  exact decksInst_of_negative hVmin.1.1 hV'min.1.1 hs hP hP' hneg

/-- **`LineFinerCoarse`** from the negative groups. -/
theorem lineFinerCoarse_of_negative (hN : LineNegativeGroups) : LineFinerCoarse :=
  lineFinerCoarse_of_decks (lineGroupedDecks_of_negative hN)

end SkewRibbonRecognition
