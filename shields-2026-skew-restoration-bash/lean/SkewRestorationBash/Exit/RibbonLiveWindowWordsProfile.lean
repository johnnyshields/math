/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBetaRealize

/-!
# Equal closed words give equal physical coframes

A connected beta board whose realization has the closed words of a connected diagram through its
span has the physical coframe of that diagram: both are determined by the sets of interior row and
column positions, and these are read off the words.
-/

namespace SkewRestorationBash

open SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowPos colPos rowSet colSet rowPos_cast colPos_cast
  rowPos_strictAnti colPos_strictAnti eq_of_image_eq rowPos_sub_colPos card_rowSet card_colSet
  coframeOf)

section Flags

variable {n m : ℕ}

/-- The physical coframe depends on a beta board only through its flag sets. -/
theorem physicalCoframe_eq_of_flags {D : BetaDiagram (n + 1)} {E : BetaDiagram (m + 1)}
    (hr : rowSet D = rowSet E) (hc : colSet D = colSet E) :
    physicalCoframe D = physicalCoframe E := by
  have hnm : n = m := by
    rw [← card_rowSet D, ← card_rowSet E, hr]
  subst hnm
  have hrp : rowPos D = rowPos E := eq_of_image_eq (rowPos_strictAnti D) (rowPos_strictAnti E) hr
  have hcp : colPos D = colPos E := eq_of_image_eq (colPos_strictAnti D) (colPos_strictAnti E) hc
  have hT : SkewCoframeRigidity.Coframe.properMatrixOf physicalCoframeLetters D =
      SkewCoframeRigidity.Coframe.properMatrixOf physicalCoframeLetters E := by
    ext i j
    simp only [SkewCoframeRigidity.Coframe.properMatrixOf, Matrix.of_apply]
    rw [← rowPos_sub_colPos D, ← rowPos_sub_colPos E, hrp, hcp]
  have hv : SkewCoframeRigidity.Coframe.topVecOf physicalCoframeLetters D =
      SkewCoframeRigidity.Coframe.topVecOf physicalCoframeLetters E := by
    ext i
    simp only [SkewCoframeRigidity.Coframe.topVecOf]
    rw [← rowPos_cast D, ← rowPos_cast E, hrp]
  unfold physicalCoframe SkewCoframeRigidity.Coframe.coframeOf
    SkewCoframeRigidity.Coframe.coframeVecOf
  rw [hT, hv, hcp]

theorem rowSet_mem_iff (D : BetaDiagram (n + 1)) (p : ℕ) :
    p ∈ rowSet D ↔ ∃ i : Fin n, D.row i.succ - D.col (Fin.last n) = (p : ℤ) := by
  unfold rowSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (rowPos_cast D i).symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by have := rowPos_cast D i; omega⟩

theorem colSet_mem_iff (D : BetaDiagram (n + 1)) (p : ℕ) :
    p ∈ colSet D ↔ ∃ j : Fin n, D.col j.castSucc - D.col (Fin.last n) = (p : ℤ) := by
  unfold colSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (colPos_cast D i).symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by have := colPos_cast D i; omega⟩

/-- Every interior row position is below the largest label. -/
theorem rowSet_lt (D : BetaDiagram (n + 1)) {p : ℕ} (hp : p ∈ rowSet D) :
    (p : ℤ) < D.largestLabel := by
  obtain ⟨i, hi⟩ := (rowSet_mem_iff D p).mp hp
  have h := D.row_strictAnti (Fin.succ_pos i)
  unfold BetaDiagram.largestLabel
  omega

/-- Every interior column position is below the largest label and positive. -/
theorem colSet_lt (D : BetaDiagram (n + 1)) {p : ℕ} (hp : p ∈ colSet D) :
    0 < p ∧ (p : ℤ) < D.largestLabel := by
  obtain ⟨i, hi⟩ := (colSet_mem_iff D p).mp hp
  have h1 := D.col_strictAnti (Fin.castSucc_lt_last i)
  have h2 := D.row_nonempty i.castSucc
  have h3 := D.row_strictAnti.antitone (Fin.zero_le i.castSucc)
  unfold BetaDiagram.largestLabel
  constructor <;> omega

/-- The row labels of the whole board, those below the largest label being the interior ones. -/
theorem rowSet_iff (D : BetaDiagram (n + 1)) {p : ℕ} (hp : (p : ℤ) < D.largestLabel) :
    p ∈ rowSet D ↔ ∃ i : Fin (n + 1), D.row i - D.col (Fin.last n) = (p : ℤ) := by
  rw [rowSet_mem_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.succ, hi⟩
  · rintro ⟨i, hi⟩
    refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
    intro h0
    unfold BetaDiagram.largestLabel at hp
    omega

theorem colSet_iff (D : BetaDiagram (n + 1)) {p : ℕ} (hp : 0 < p) :
    p ∈ colSet D ↔ ∃ i : Fin (n + 1), D.col i - D.col (Fin.last n) = (p : ℤ) := by
  rw [colSet_mem_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.castSucc, hi⟩
  · rintro ⟨i, hi⟩
    refine Fin.lastCases ?_ (fun j hj => ⟨j, hj⟩) i hi
    intro h0
    omega

end Flags

section Words

open SkewGluing

/-- A connected beta board whose realization has the closed words of a connected diagram of the
same span has the physical coframe of that diagram. -/
theorem physicalCoframe_eq_of_words {m w : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected)
    (W : Diagram) (hW : IsConnectedSkew W)
    (hUw : SkewCoframeRigidity.Coframe.span U = w) (hWw : span W = w)
    (hwords : ∀ k : ℕ, k ≤ w →
      Xw (betaRealize U hU) (k : ℤ) = Xw W (k : ℤ) ∧ Yw (betaRealize U hU) (k : ℤ) = Yw W (k : ℤ)) :
    physicalCoframe U = cellPhysicalCoframe W := by
  classical
  let P := profileBetaDiagram (cellProfile W).2
  have hPlast : P.col (Fin.last _) = 0 := by
    change (cellProfile W).2.zeta (Fin.last _) = 0
    exact Profile.zeta_last _
  have hxi0 : (w : ℤ) = (cellProfile W).2.xi 0 := by
    rw [← hWw]; exact SkewRibbonPeriod.span_eq_xi_zero hW
  have hPlab : P.largestLabel = (w : ℤ) := by
    unfold BetaDiagram.largestLabel
    rw [hPlast]
    change (cellProfile W).2.xi 0 - 0 = _
    omega
  have hUlab : U.largestLabel = (w : ℤ) := by
    have h1 := hU.1
    have h2 := U.row_nonempty 0
    have h3 := U.col_strictAnti.antitone (Fin.zero_le (Fin.last m))
    have h4 : (0 : ℤ) ≤ U.largestLabel := by
      unfold BetaDiagram.largestLabel; omega
    have h5 : ((SkewCoframeRigidity.Coframe.span U : ℕ) : ℤ) = U.largestLabel := by
      unfold SkewCoframeRigidity.Coframe.span; omega
    omega
  have hV := betaRealize_connected U hU
  have hspanV : span (betaRealize U hU) = w := betaRealize_span_eq U hU hUw
  have hrow : SkewCoframeRigidity.Coframe.rowSet U = SkewCoframeRigidity.Coframe.rowSet P := by
    ext p
    by_cases hpw : p < w
    · rw [rowSet_iff U (by omega), rowSet_iff P (by omega)]
      have h1 := native_beta_words hV (k := (p : ℤ)) (by omega) (by rw [hspanV]; omega)
      have h2 := native_beta_words hW (k := (p : ℤ)) (by omega) (by rw [hWw]; omega)
      have h3 := (hwords p (by omega)).1
      have hX1 := betaRealize_mem_betaX U hU p
      have hX2 : ((p : ℤ) ∈ SkewRibbonPeriod.betaX W) ↔ ∃ i, (cellProfile W).2.xi i = p := by
        unfold SkewRibbonPeriod.betaX; simp
      have hc : (∃ i, U.row i - U.col (Fin.last m) = (p : ℤ)) ↔
          ∃ i, (cellProfile W).2.xi i = (p : ℤ) := by
        rw [← hX1, ← hX2, h1.1, h2.1, h3]
      rw [hc]
      change _ ↔ ∃ i, (cellProfile W).2.xi i - (cellProfile W).2.zeta (Fin.last _) = _
      rw [Profile.zeta_last]
      simp
    · constructor
      · intro h; exact absurd (by have := rowSet_lt U h; omega) hpw
      · intro h; exact absurd (by have := rowSet_lt P h; omega) hpw
  have hcol : SkewCoframeRigidity.Coframe.colSet U = SkewCoframeRigidity.Coframe.colSet P := by
    ext p
    by_cases hp : 0 < p ∧ p < w
    · rw [colSet_iff U hp.1, colSet_iff P hp.1]
      have h1 := native_beta_words hV (k := (p : ℤ)) (by omega) (by rw [hspanV]; omega)
      have h2 := native_beta_words hW (k := (p : ℤ)) (by omega) (by rw [hWw]; omega)
      have h3 := (hwords p (by omega)).2
      have hY1 := betaRealize_mem_betaY U hU p
      have hY2 : ((p : ℤ) ∈ SkewRibbonPeriod.betaY W) ↔ ∃ i, (cellProfile W).2.zeta i = p := by
        unfold SkewRibbonPeriod.betaY; simp
      have hc : (∃ i, U.col i - U.col (Fin.last m) = (p : ℤ)) ↔
          ∃ i, (cellProfile W).2.zeta i = (p : ℤ) := by
        rw [← hY1, ← hY2, h1.2, h2.2, h3]
      rw [hc]
      change _ ↔ ∃ i, (cellProfile W).2.zeta i - (cellProfile W).2.zeta (Fin.last _) = _
      rw [Profile.zeta_last]
      simp
    · constructor
      · intro h
        have := colSet_lt U h
        exact absurd ⟨this.1, by omega⟩ hp
      · intro h
        have := colSet_lt P h
        exact absurd ⟨this.1, by omega⟩ hp
  exact physicalCoframe_eq_of_flags hrow hcol

/-- Two connected diagrams of the same span with the same closed words through the span have the
same physical coframe. -/
theorem cellPhysicalCoframe_eq_of_words {w : ℕ} (V W : Diagram) (hV : IsConnectedSkew V)
    (hW : IsConnectedSkew W) (hVw : span V = w) (hWw : span W = w)
    (hwords : ∀ k : ℕ, k ≤ w → Xw V (k : ℤ) = Xw W (k : ℤ) ∧ Yw V (k : ℤ) = Yw W (k : ℤ)) :
    cellPhysicalCoframe V = cellPhysicalCoframe W := by
  classical
  let PV := profileBetaDiagram (cellProfile V).2
  let PW := profileBetaDiagram (cellProfile W).2
  have hPV : PV.col (Fin.last _) = 0 := by
    change (cellProfile V).2.zeta (Fin.last _) = 0
    exact Profile.zeta_last _
  have hPW : PW.col (Fin.last _) = 0 := by
    change (cellProfile W).2.zeta (Fin.last _) = 0
    exact Profile.zeta_last _
  have hxV : (w : ℤ) = (cellProfile V).2.xi 0 := by
    rw [← hVw]; exact SkewRibbonPeriod.span_eq_xi_zero hV
  have hxW : (w : ℤ) = (cellProfile W).2.xi 0 := by
    rw [← hWw]; exact SkewRibbonPeriod.span_eq_xi_zero hW
  have hlV : PV.largestLabel = (w : ℤ) := by
    unfold BetaDiagram.largestLabel
    rw [hPV]
    change (cellProfile V).2.xi 0 - 0 = _
    omega
  have hlW : PW.largestLabel = (w : ℤ) := by
    unfold BetaDiagram.largestLabel
    rw [hPW]
    change (cellProfile W).2.xi 0 - 0 = _
    omega
  have hrow : SkewCoframeRigidity.Coframe.rowSet PV = SkewCoframeRigidity.Coframe.rowSet PW := by
    ext p
    by_cases hpw : p < w
    · rw [rowSet_iff PV (by omega), rowSet_iff PW (by omega)]
      have h1 := native_beta_words hV (k := (p : ℤ)) (by omega) (by rw [hVw]; omega)
      have h2 := native_beta_words hW (k := (p : ℤ)) (by omega) (by rw [hWw]; omega)
      have h3 := (hwords p (by omega)).1
      have hX1 : ((p : ℤ) ∈ SkewRibbonPeriod.betaX V) ↔ ∃ i, (cellProfile V).2.xi i = p := by
        unfold SkewRibbonPeriod.betaX; simp
      have hX2 : ((p : ℤ) ∈ SkewRibbonPeriod.betaX W) ↔ ∃ i, (cellProfile W).2.xi i = p := by
        unfold SkewRibbonPeriod.betaX; simp
      have hc : (∃ i, (cellProfile V).2.xi i = (p : ℤ)) ↔ ∃ i, (cellProfile W).2.xi i = (p : ℤ) := by
        rw [← hX1, ← hX2, h1.1, h2.1, h3]
      change (∃ i, (cellProfile V).2.xi i - (cellProfile V).2.zeta (Fin.last _) = _) ↔
        ∃ i, (cellProfile W).2.xi i - (cellProfile W).2.zeta (Fin.last _) = _
      rw [Profile.zeta_last, Profile.zeta_last]
      simpa using hc
    · constructor
      · intro h; exact absurd (by have := rowSet_lt PV h; omega) hpw
      · intro h; exact absurd (by have := rowSet_lt PW h; omega) hpw
  have hcol : SkewCoframeRigidity.Coframe.colSet PV = SkewCoframeRigidity.Coframe.colSet PW := by
    ext p
    by_cases hp : 0 < p ∧ p < w
    · rw [colSet_iff PV hp.1, colSet_iff PW hp.1]
      have h1 := native_beta_words hV (k := (p : ℤ)) (by omega) (by rw [hVw]; omega)
      have h2 := native_beta_words hW (k := (p : ℤ)) (by omega) (by rw [hWw]; omega)
      have h3 := (hwords p (by omega)).2
      have hY1 : ((p : ℤ) ∈ SkewRibbonPeriod.betaY V) ↔ ∃ i, (cellProfile V).2.zeta i = p := by
        unfold SkewRibbonPeriod.betaY; simp
      have hY2 : ((p : ℤ) ∈ SkewRibbonPeriod.betaY W) ↔ ∃ i, (cellProfile W).2.zeta i = p := by
        unfold SkewRibbonPeriod.betaY; simp
      have hc : (∃ i, (cellProfile V).2.zeta i = (p : ℤ)) ↔
          ∃ i, (cellProfile W).2.zeta i = (p : ℤ) := by
        rw [← hY1, ← hY2, h1.2, h2.2, h3]
      change (∃ i, (cellProfile V).2.zeta i - (cellProfile V).2.zeta (Fin.last _) = _) ↔
        ∃ i, (cellProfile W).2.zeta i - (cellProfile W).2.zeta (Fin.last _) = _
      rw [Profile.zeta_last, Profile.zeta_last]
      simpa using hc
    · constructor
      · intro h
        have := colSet_lt PV h
        exact absurd ⟨this.1, by omega⟩ hp
      · intro h
        have := colSet_lt PW h
        exact absurd ⟨this.1, by omega⟩ hp
  exact physicalCoframe_eq_of_flags hrow hcol

end Words

end SkewRestorationBash
