-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineRowProofsComp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineRowProofsComp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineRowProofsComp.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineRowProofsIdent

/-!
# The companion identity `s_E^2 = h_w s_{F_R} + s_{F_C}`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`), `rt:line-companion`.

For a legal horizontal row mark `ω` of case (a) on a connected `E` with the two extra
non-vanishing conditions `Xw E Q = 0` and `Yw E w = 0` at positive width, the column companion
`Col₂ ∘_ω E` has the flag lists `(Q + X) ∪ X`, `(Q + Y) ∪ Y`.  Its Schur function is the
determinant of `colMatrix` (`det_colMatrix`), so that
`s_E^2 = h_w s_{Row₂ ∘_ω E} + s_{Col₂ ∘_ω E}`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

variable {n : ℕ}

/-- The flag facts of a row mark that make the lower left block of the column companion a single
entry. -/
theorem rowFlags_of_rowMark {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .a)
    (hrow : IsRowMark ω) (hA : IsConnectedSkew ω.E) {P : Profile n}
    (hP : cellProfile ω.E = ⟨n, P⟩) (hXQ : 1 ≤ (ω.width : ℤ) → Xw ω.E ω.period = 0)
    (hYw : 1 ≤ (ω.width : ℤ) → Yw ω.E ω.width = 0) :
    P.xi 0 = ω.period + ω.width ∧ (∀ i : Fin (n + 1), ω.width < P.xi i) ∧
      (∀ i : Fin (n + 1), i ≠ 0 → P.xi i < ω.period) ∧
      (∀ j : Fin (n + 1), P.zeta j < ω.period) ∧
      (∀ j : Fin (n + 1), j ≠ Fin.last n → (ω.width : ℤ) < P.zeta j) := by
  have hwin := endRows_of_rowMark hl hc hrow
  obtain ⟨hr, hsp⟩ := period_span hl
  have hS := xi_zero_profile hA hP
  have hmx : ∀ i : Fin (n + 1), (P.xi i) ∈ betaX ω.E := fun i =>
    (mem_betaX_profile hP _).mpr ⟨i, rfl⟩
  have hmy : ∀ j : Fin (n + 1), (P.zeta j) ∈ betaY ω.E := fun j =>
    (mem_betaY_profile hP _).mpr ⟨j, rfl⟩
  have hXw1 : ∀ i : Fin (n + 1), ω.width < P.xi i := by
    intro i
    by_contra hle
    have hle := not_lt.mp hle
    have h1 := P.xi_pos i
    obtain ⟨-, -, hx1⟩ := (mem_betaX_iff_Xw hA _).mp (hmx i)
    rcases hle.lt_or_eq with hlt | heq
    · have := (hwin (P.xi i) (Or.inl ⟨by omega, hlt⟩)).1
      omega
    · have hph := hasPhases_of_endRows hl hc hwin
      have := (rowMark_ports hl hc hph).1
      rw [heq] at hx1
      omega
  refine ⟨by omega, hXw1, ?_, ?_, ?_⟩
  · intro i hi
    have h1 : P.xi i < P.xi 0 := P.xi_strictAnti (Fin.pos_iff_ne_zero.mpr hi)
    obtain ⟨-, -, hx1⟩ := (mem_betaX_iff_Xw hA _).mp (hmx i)
    by_contra hge
    have hge := not_lt.mp hge
    rcases hge.lt_or_eq with hlt | heq
    · have := (hwin (P.xi i) (Or.inr ⟨hlt, by omega⟩)).1
      omega
    · have hw1 : 1 ≤ (ω.width : ℤ) := by omega
      have := hXQ hw1
      rw [← heq] at hx1
      omega
  · intro j
    have h1 : P.zeta j < P.xi 0 := by
      have := P.xi_sub_zeta j; have := P.r_pos j
      have : P.xi j ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le j)
      omega
    obtain ⟨-, -, hy1⟩ := (mem_betaY_iff_Yw hA _).mp (hmy j)
    by_contra hge
    have hge := not_lt.mp hge
    rcases hge.lt_or_eq with hlt | heq
    · have := (hwin (P.zeta j) (Or.inr ⟨hlt, by omega⟩)).2
      omega
    · have hph := hasPhases_of_endRows hl hc hwin
      have := (rowMark_ports hl hc hph).2.2
      rw [← heq] at hy1
      omega
  · intro j hj
    have hpos : 0 < P.zeta j := by
      have := P.zeta_strictAnti (Fin.lt_last_iff_ne_last.mpr hj)
      rw [P.zeta_last] at this
      exact this
    obtain ⟨-, -, hy1⟩ := (mem_betaY_iff_Yw hA _).mp (hmy j)
    by_contra hle
    have hle := not_lt.mp hle
    rcases hle.lt_or_eq with hlt | heq
    · have := (hwin (P.zeta j) (Or.inl ⟨hpos, hlt⟩)).2
      omega
    · have hw1 : 1 ≤ (ω.width : ℤ) := by omega
      have := hYw hw1
      rw [heq] at hy1
      omega

theorem exists_rowC_iff (P : Profile n) (Q k : ℤ) :
    (∃ b, rowC P Q b = k) ↔ (∃ a, flagRow P Q a = k) ∨ k = P.xi 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    by_cases hb : b.val < n + 1
    · left
      refine ⟨⟨b.val, by omega⟩, ?_⟩
      unfold rowC flagRow
      rw [dif_pos hb, dif_pos hb]
    · by_cases hb1 : b.val = n + 1
      · right
        unfold rowC
        rw [dif_neg hb]
        congr 1
        exact Fin.ext (by simp [hb1])
      · left
        refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
        unfold rowC flagRow
        rw [dif_neg hb, dif_neg (by simp; omega)]
        congr 1
        exact Fin.ext (by simp; omega)
  · rintro (⟨a, rfl⟩ | rfl)
    · by_cases ha : a.val < n + 1
      · refine ⟨⟨a.val, by omega⟩, ?_⟩
        unfold rowC flagRow
        rw [dif_pos ha, dif_pos ha]
      · refine ⟨⟨a.val + 1, by omega⟩, ?_⟩
        unfold rowC flagRow
        rw [dif_neg (by simp; omega), dif_neg ha]
        congr 1
        exact Fin.ext (by simp)
    · refine ⟨⟨n + 1, by omega⟩, ?_⟩
      unfold rowC
      rw [dif_neg (lt_irrefl _)]
      congr 1
      exact Fin.ext (by simp)

theorem exists_colC_iff (P : Profile n) (Q k : ℤ) :
    (∃ b, colC P Q b = k) ↔ (∃ a, flagCol P Q a = k) ∨ k = Q := by
  constructor
  · rintro ⟨b, rfl⟩
    by_cases hb : b.val < n
    · left
      refine ⟨⟨b.val, by omega⟩, ?_⟩
      unfold colC flagCol
      rw [dif_pos (show b.val < n + 1 by omega), dif_pos hb]
    · by_cases hb1 : b.val = n
      · right
        unfold colC
        rw [dif_pos (show b.val < n + 1 by omega)]
        have : (⟨b.val, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hb1
        rw [this, P.zeta_last]; ring
      · have hb2 : ¬ b.val < n + 1 := by omega
        left
        refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
        unfold colC flagCol
        rw [dif_neg hb2, dif_neg (show ¬ (b.val - 1 < n) by omega)]
        congr 1
        exact Fin.ext (by simp; omega)
  · rintro (⟨a, rfl⟩ | rfl)
    · by_cases ha : a.val < n
      · refine ⟨⟨a.val, by omega⟩, ?_⟩
        unfold colC flagCol
        rw [dif_pos (show a.val < n + 1 by omega), dif_pos ha]
      · refine ⟨⟨a.val + 1, by omega⟩, ?_⟩
        unfold colC flagCol
        rw [dif_neg (show ¬ (a.val + 1 < n + 1) by omega), dif_neg ha]
        congr 1
        exact Fin.ext (by simp)
    · refine ⟨⟨n, by omega⟩, ?_⟩
      unfold colC
      rw [dif_pos (show n < n + 1 by omega)]
      have : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [this, P.zeta_last]; ring

/-- **The Schur function of the column companion** is the determinant of `colMatrix`. -/
theorem cellSchur_colCopy {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .a)
    (hrow : IsRowMark ω) (hA : IsConnectedSkew ω.E) {P : Profile n}
    (hP : cellProfile ω.E = ⟨n, P⟩) (hXQ : 1 ≤ (ω.width : ℤ) → Xw ω.E ω.period = 0)
    (hYw : 1 ≤ (ω.width : ℤ) → Yw ω.E ω.width = 0) :
    (∃ P'' : Profile (n + 1 + n), cellProfile (colCopy ω) = ⟨n + 1 + n, P''⟩) ∧
      cellSchur (colCopy ω) = (colMatrix P ω.period).det := by
  obtain ⟨hS, hXw1, hxQ, hyQ, hzw⟩ := rowFlags_of_rowMark hl hc hrow hA hP hXQ hYw
  have hwin := endRows_of_rowMark hl hc hrow
  have hph := hasPhases_of_endRows hl hc hwin
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨-, P', hP', hxi, hzeta⟩ := twoCopyFlags_of_endRows hwin hl hc hA n P hP
  have hQ : (span ω.E : ℤ) - ω.width = ω.period := by omega
  simp only [hQ] at hxi hzeta
  have hT : IsConnectedSkew (twoCopy ω) := hl.isConnectedSkew_compose row2_connected
  have hC : IsConnectedSkew (colCopy ω) := hl.isConnectedSkew_compose col2_connected
  have hspT : (span (twoCopy ω) : ℤ) = 2 * ω.period + ω.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hl, span_row2]
  have hspC : (span (colCopy ω) : ℤ) = 2 * ω.period + ω.width := by
    unfold colCopy; rw [MarkedInner.span_compose col2_connected hl, span_col2]
  have hxT : ∀ k, k ∈ betaX (twoCopy ω) ↔ ∃ a, flagRow P ω.period a = k := by
    intro k
    rw [mem_betaX_profile hP']
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨_, (hxi a).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨Fin.cast (by omega) a, by rw [hxi]; simp⟩
  have hyT : ∀ k, k ∈ betaY (twoCopy ω) ↔ ∃ a, flagCol P ω.period a = k := by
    intro k
    rw [mem_betaY_profile hP']
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨_, (hzeta a).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨Fin.cast (by omega) a, by rw [hzeta]; simp⟩
  have hxC : ∀ k, k ∈ betaX (colCopy ω) ↔ k ∈ betaX (twoCopy ω) ∨ k = ω.period + ω.width := by
    intro k
    rw [mem_betaX_iff_Xw hC, mem_betaX_iff_Xw hT]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [Xw_colCopy hl hc hph (by omega) (by omega)] at h3
      by_cases hk : k = ω.period + ω.width
      · right; exact hk
      · rw [if_neg hk] at h3
        left; exact ⟨h1, by omega, h3⟩
    · rintro (⟨h1, h2, h3⟩ | hk)
      · refine ⟨h1, by omega, ?_⟩
        rw [Xw_colCopy hl hc hph (by omega) (by omega)]
        split_ifs <;> first | rfl | exact h3
      · refine ⟨by omega, by omega, ?_⟩
        rw [Xw_colCopy hl hc hph (by omega) (by omega), if_pos hk]
  have hyC : ∀ k, k ∈ betaY (colCopy ω) ↔ k ∈ betaY (twoCopy ω) ∨ k = ω.period := by
    intro k
    rw [mem_betaY_iff_Yw hC, mem_betaY_iff_Yw hT]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [Yw_colCopy hl hc hph h1 (by omega)] at h3
      by_cases hk : k = ω.period
      · right; exact hk
      · rw [if_neg hk] at h3
        left; exact ⟨h1, by omega, h3⟩
    · rintro (⟨h1, h2, h3⟩ | hk)
      · refine ⟨h1, by omega, ?_⟩
        rw [Yw_colCopy hl hc hph h1 (by omega)]
        split_ifs <;> first | rfl | exact h3
      · refine ⟨by omega, by omega, ?_⟩
        rw [Yw_colCopy hl hc hph (by omega) (by omega), if_pos hk]
  have hm : n + 1 + n + 1 = n + 1 + (n + 1) := by omega
  have hrowA : StrictAnti (rowC P ω.period) := by
    intro a b hab
    rw [Fin.lt_def] at hab
    unfold rowC
    split_ifs with hb ha ha
    · have := P.xi_strictAnti (show (⟨a.val, ha⟩ : Fin (n + 1)) < ⟨b.val, hb⟩ from hab)
      omega
    · omega
    · have h1 := hXw1 ⟨a.val, ha⟩
      have h2 : P.xi ⟨b.val - (n + 1), by omega⟩ ≤ P.xi 0 :=
        P.xi_strictAnti.antitone (Fin.zero_le _)
      have := P.xi_pos ⟨b.val - (n + 1), by omega⟩
      omega
    · exact P.xi_strictAnti (show (⟨a.val - (n + 1), by omega⟩ : Fin (n + 1)) <
        ⟨b.val - (n + 1), by omega⟩ from by rw [Fin.lt_def]; simp; omega)
  have hcolA : StrictAnti (colC P ω.period) := by
    intro a b hab
    rw [Fin.lt_def] at hab
    unfold colC
    split_ifs with hb ha ha
    · have := P.zeta_strictAnti (show (⟨a.val, ha⟩ : Fin (n + 1)) < ⟨b.val, hb⟩ from hab)
      omega
    · omega
    · have h1 := hyQ ⟨b.val - (n + 1), by omega⟩
      have h2 := zeta_nonneg_ident P ⟨a.val, ha⟩
      omega
    · exact P.zeta_strictAnti (show (⟨a.val - (n + 1), by omega⟩ : Fin (n + 1)) <
        ⟨b.val - (n + 1), by omega⟩ from by rw [Fin.lt_def]; simp; omega)
  obtain ⟨P'', hP'', hx'', hz''⟩ := exists_cellProfile_of_betas (D := colCopy ω)
    (m := n + 1 + n) (fun a => rowC P ω.period (Fin.cast hm a))
    (fun a => colC P ω.period (Fin.cast hm a))
    (fun a b hab => hrowA (by rw [Fin.lt_def] at hab ⊢; simpa using hab))
    (fun a b hab => hcolA (by rw [Fin.lt_def] at hab ⊢; simpa using hab))
    (fun k => by
      rw [hxC, hxT, ← hS, ← exists_rowC_iff]
      exact ⟨fun ⟨b, hb⟩ => ⟨Fin.cast hm.symm b, by simpa using hb⟩, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩)
    (fun k => by
      rw [hyC, hyT, ← exists_colC_iff]
      exact ⟨fun ⟨b, hb⟩ => ⟨Fin.cast hm.symm b, by simpa using hb⟩, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩)
  refine ⟨⟨P'', hP''⟩, ?_⟩
  rw [cellSchur_of_isConnectedSkew hC, hP'']
  change P''.schur = _
  unfold Profile.schur
  have hmat : (Matrix.of fun i j : Fin (n + 1 + n + 1) => hh (P''.xi i - P''.zeta j))
      = (colMatrix P ω.period).submatrix (Fin.cast hm) (Fin.cast hm) := by
    refine Matrix.ext fun a b => ?_
    simp [colMatrix, hx'', hz'']
  rw [hmat]
  exact Matrix.det_submatrix_equiv_self (finCongr hm) _

/-- The row counts of the two companions: `2m - 1` and `2m` for a source of `m` rows. -/
theorem numRows_companions {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .a)
    (hrow : IsRowMark ω) (hA : IsConnectedSkew ω.E) {P : Profile n}
    (hP : cellProfile ω.E = ⟨n, P⟩) (hXQ : 1 ≤ (ω.width : ℤ) → Xw ω.E ω.period = 0)
    (hYw : 1 ≤ (ω.width : ℤ) → Yw ω.E ω.width = 0) :
    numRows (twoCopy ω) + 1 = 2 * numRows ω.E ∧ numRows (colCopy ω) = 2 * numRows ω.E := by
  have hwin := endRows_of_rowMark hl hc hrow
  obtain ⟨-, P', hP', -, -⟩ := twoCopyFlags_of_endRows hwin hl hc hA n P hP
  obtain ⟨⟨P'', hP''⟩, -⟩ := cellSchur_colCopy hl hc hrow hA hP hXQ hYw
  have hT : IsConnectedSkew (twoCopy ω) := hl.isConnectedSkew_compose row2_connected
  have hC : IsConnectedSkew (colCopy ω) := hl.isConnectedSkew_compose col2_connected
  have e1 := (cellProfile_spec hT).1
  have e2 := (cellProfile_spec hC).1
  have e3 := (cellProfile_spec hA).1
  rw [hP'] at e1
  rw [hP''] at e2
  rw [hP] at e3
  simp only at e1 e2 e3
  omega

/-- **`rt:line-companion`**, `s_E^2 = h_w s_{F_R} + s_{F_C}`. -/
theorem companion_identity {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .a)
    (hrow : IsRowMark ω) (hA : IsConnectedSkew ω.E) {P : Profile n}
    (hP : cellProfile ω.E = ⟨n, P⟩) (hXQ : 1 ≤ (ω.width : ℤ) → Xw ω.E ω.period = 0)
    (hYw : 1 ≤ (ω.width : ℤ) → Yw ω.E ω.width = 0) :
    cellSchur ω.E ^ 2 = hh ω.width * cellSchur (twoCopy ω) + cellSchur (colCopy ω) := by
  obtain ⟨hS, hXw1, hxQ, hyQ, hzw⟩ := rowFlags_of_rowMark hl hc hrow hA hP hXQ hYw
  obtain ⟨-, hCol⟩ := cellSchur_colCopy hl hc hrow hA hP hXQ hYw
  have hwin := endRows_of_rowMark hl hc hrow
  obtain ⟨hr, hsp⟩ := period_span hl
  have hQ : (span ω.E : ℤ) - ω.width = ω.period := by omega
  have hRow := cellSchur_twoCopy_of_endRows hwin hl hc hA hP
  rw [hQ] at hRow
  have hdet := det_colMatrix P ω.period ω.width hS hxQ hzw
  have hA0 : (jtMatrix P 0).det = P.schur := det_jtMatrix_zero P
  have hs : cellSchur ω.E = P.schur := by rw [cellSchur_of_isConnectedSkew hA, hP]
  have hspl := det_spliceMatrix (jtMatrix P 0) (jtMatrix P ω.period)
    (by rw [det_jtMatrix_zero]; exact schur_ne_zero P)
  rw [hCol, hdet, hRow, hA0]
  have : (spliceMatrix (jtMatrix P 0) (jtMatrix P ω.period)).det = globalScalar P ω.period := hspl
  rw [this, hs]
  ring

end SkewRibbonRecognition
