-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineRowProofsSchur.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineRowProofsSchur.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineRowProofsSchur.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineRowProofsComp
import SkewRibbonRecognition.Reduction.DominoProbeProof

/-!
# The row companions agree

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`, `g = 1`), the passage from equal original whole
parents to equal row companions.

Each original parent is `Row₂ ∘_ω E` or `Col₂ ∘_ω E` up to translation (`cellSchur_compose_domino`).
The row counts `2m - 1` and `2m` forbid a row selector against a column selector, and
`companion_identity` turns equality of either selector, with `s_E = s_U`, into equality of the
row companions.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewGluing.Plan SkewRibbonPeriod

theorem rowCells_two_eq : rowCells 0 2 = row2 := by
  rw [row2_eq', SkewGluing.translate_zero]

theorem translate_antitranspose_rowCells (t : ℤ × ℤ) :
    translate t (antitranspose (rowCells 0 2)) = translate (t - (1, 0)) col2 := by
  rw [col2_eq, SkewGluing.translate_translate]
  congr 1
  ext <;> simp

/-- **A domino parent is a companion.**  For a legal mark and a domino outer, the composite has
the Schur function of the row companion or of the column companion. -/
theorem cellSchur_compose_domino {ω : MarkedInner} {D : Diagram} (hD : IsDomino D) :
    cellSchur (ω.compose D) = cellSchur (twoCopy ω) ∨
      cellSchur (ω.compose D) = cellSchur (colCopy ω) := by
  obtain ⟨t, rfl | rfl⟩ := hD
  · left
    have hne : (rowCells 0 2).Nonempty := by rw [rowCells_two_eq]; exact ⟨(0, 0), by simp [row2]⟩
    rw [MarkedInner.compose_translate_outer t hne ω, cellSchur_translate, rowCells_two_eq]
    rfl
  · right
    have hne : col2.Nonempty := ⟨(0, 0), by simp [col2]⟩
    rw [translate_antitranspose_rowCells, MarkedInner.compose_translate_outer _ hne ω,
      cellSchur_translate]
    rfl

theorem hh_nonneg_ne_zero {m : ℤ} (hm : 0 ≤ m) : hh m ≠ 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  rw [hh_natCast]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hPos_zero]
  · have := hPos_pnat ⟨k, hk⟩
    simp only [PNat.mk_coe] at this
    rw [this]
    exact MvPolynomial.X_ne_zero _

theorem lift_profile {μ : MarkedInner} {V E : Diagram} {s : RowShift} {u : ℤ × ℤ}
    (hs : μ.IsRowMark s u) (hV : IsConnectedSkew V) {t : ℤ × ℤ}
    (hE : E = SkewGluing.translate t (μ.compose V)) :
    ∃ (k : ℕ) (P : Profile k), cellProfile E = ⟨k, P.lift s⟩ := by
  rcases hPV : cellProfile V with ⟨k, P⟩
  exact ⟨k, P, (cellProfile_inner_of_row hs hV hE hPV).2⟩

/-- **`LineRowSchur`.**  Given the two row marks, equality of the original whole parents gives
equality of the row companions. -/
theorem lineRowSchur : LineRowSchur := by
  intro n F H χ ψ η₂ μ V V' hset hg hrowμ hrω hcω hrη hcη
  obtain ⟨h, hp, hD2, -, hη, hVmin, hV'min, hs, -, hnd, -⟩ := hset
  have hμ := hVmin.1
  have hV : IsConnectedSkew V := hμ.1
  have hV' : IsConnectedSkew V' := hV'min.1.1
  have hlμ : μ.IsLegal := hμ.2.2.2
  obtain ⟨s, u, hsμ⟩ := exists_isRowMark_of_row hμ.2.2.2 hrowμ hμ.2.2.1
  have hq : μ.period = s.q := hsμ.period
  have hlχ : χ.ω.IsLegal := h.properF.2.2.2
  have hlη : η₂.IsLegal := by
    rcases hη with rfl | rfl
    · exact h.properH.2.2.2
    · exact MarkedInner.isLegal_rotate h.properH.2.2.2
  have hpη : η₂.period = χ.period := by
    rw [hp]; rcases hη with rfl | rfl
    · rfl
    · exact MarkedInner.period_rotate _
  have hQ : ¬ (s.q : ℤ) ∣ χ.period := by rw [← hq]; exact hnd
  obtain ⟨t0, ht0⟩ := hVmin.2.1
  obtain ⟨t1, ht1⟩ := hV'min.2.1
  have hEc : IsConnectedSkew χ.ω.E := hlχ.1.1
  have hUc : IsConnectedSkew η₂.E := hlη.1.1
  obtain ⟨k, P, hEP⟩ := lift_profile hsμ hV ht0
  obtain ⟨k', P', hUP⟩ := lift_profile hsμ hV' ht1
  obtain ⟨-, -, hEx⟩ := rowMark_case_of_lift hlχ hEP hQ
  obtain ⟨-, -, hUx⟩ := rowMark_case_of_lift hlη hUP (by rw [hpη]; exact hQ)
  have hXQ1 := fun h1 => (hEx h1).1
  have hYw1 := fun h1 => (hEx h1).2
  have hXQ2 := fun h1 => (hUx h1).1
  have hYw2 := fun h1 => (hUx h1).2
  -- equal source functions, widths and periods
  have hsEU : cellSchur χ.ω.E = cellSchur η₂.E := by
    have h1 := cellSchur_compose_eq hlμ hV hV' hs
    have e1 : χ.ω.E = SkewGluing.translate t0 (μ.compose V) := ht0
    have e2 : η₂.E = SkewGluing.translate t1 (μ.compose V') := ht1
    rw [e1, e2, cellSchur_translate, cellSchur_translate]
    exact h1
  have hFc : IsConnectedSkew χ.parent := h.properF.2.2.2.isConnectedSkew_compose h.properF.1
  have hHc : IsConnectedSkew ψ.parent := h.properH.2.2.2.isConnectedSkew_compose h.properH.1
  obtain ⟨tF, hF⟩ := h.minF.2.1
  obtain ⟨tH, hH⟩ := h.minH.2.1
  have hsch : cellSchur χ.parent = cellSchur ψ.parent := by
    have := h.schur
    rwa [hF, hH, cellSchur_translate, cellSchur_translate] at this
  have hew := equal_width_ribbon h.properF h.properH h.minF.2.1 h.minH.2.1 h.schur hp
    (ribbon_interior_empty h.ribbon)
  have hψrib : IsRibbon ψ.D := isRibbon_of_interior_empty h.properH.1 hew.2.2
  have hDχ : IsDomino χ.D := ribbon_two_isDomino h.ribbon hD2
  have hDψ : IsDomino ψ.D := by
    refine ribbon_two_isDomino hψrib ?_
    have h1 := hψrib.2
    have h2 := h.ribbon.2
    have h3 := hDχ.span
    have := hew.2.1
    omega
  have hwψ : χ.ω.width = η₂.width := by
    rw [hew.1]; rcases hη with rfl | rfl
    · rfl
    · exact (MarkedInner.width_rotate _).symm
  have hsF : cellSchur (χ.ω.compose χ.D) = cellSchur χ.parent := rfl
  have hsH : cellSchur (η₂.compose ψ.D) = cellSchur ψ.parent := by
    rcases hη with rfl | rfl
    · rfl
    · exact (cellSchur_compose_eq_rotate_compose h.properH.2.2.2 h.properH.1 h.properH.1 rfl).symm
  -- the identities and row counts for both marks
  have idχ := companion_identity hlχ hcω hrω hEc hEP hXQ1 hYw1
  have idη := companion_identity hlη hcη hrη hUc hUP hXQ2 hYw2
  obtain ⟨nrTχ, nrCχ⟩ := numRows_companions hlχ hcω hrω hEc hEP hXQ1 hYw1
  obtain ⟨nrTη, nrCη⟩ := numRows_companions hlη hcη hrη hUc hUP hXQ2 hYw2
  have hnrE : numRows χ.ω.E = numRows η₂.E := numRows_eq_of_cellSchur_eq hEc hUc hsEU
  have hTχ : IsConnectedSkew (twoCopy χ.ω) := hlχ.isConnectedSkew_compose row2_connected
  have hCχ : IsConnectedSkew (colCopy χ.ω) := hlχ.isConnectedSkew_compose col2_connected
  have hTη : IsConnectedSkew (twoCopy η₂) := hlη.isConnectedSkew_compose row2_connected
  have hCη : IsConnectedSkew (colCopy η₂) := hlη.isConnectedSkew_compose col2_connected
  have hhw : hh (η₂.width : ℤ) ≠ 0 := hh_nonneg_ne_zero (by positivity)
  have hmain : cellSchur (χ.ω.compose χ.D) = cellSchur (η₂.compose ψ.D) := by
    rw [hsF, hsH]; exact hsch
  have hwZ : (χ.ω.width : ℤ) = η₂.width := by exact_mod_cast hwψ
  rw [hwZ] at idχ
  rcases cellSchur_compose_domino (ω := χ.ω) hDχ with a | a <;>
    rcases cellSchur_compose_domino (ω := η₂) hDψ with b | b
  · rw [← a, ← b]; exact hmain
  · exfalso
    have e := hmain; rw [a, b] at e
    have := numRows_eq_of_cellSchur_eq hTχ hCη e
    omega
  · exfalso
    have e := hmain; rw [a, b] at e
    have := numRows_eq_of_cellSchur_eq hCχ hTη e
    omega
  · have e := hmain; rw [a, b] at e
    have h2 : hh (η₂.width : ℤ) * cellSchur (twoCopy χ.ω) =
        hh (η₂.width : ℤ) * cellSchur (twoCopy η₂) := by
      have : cellSchur χ.ω.E ^ 2 = cellSchur η₂.E ^ 2 := by rw [hsEU]
      rw [idχ, idη, e] at this
      linear_combination this
    exact mul_left_cancel₀ hhw h2

/-- **`LineRowCompanion`** (`rt:line-finer`, `g = 1`): at a horizontal finer with
`gcd (r, Q) = 1`, both actual upper marks are literal rows of case (a) and the row companions have
equal Schur functions. -/
theorem lineRowCompanion_proved : LineRowCompanion :=
  lineRowCompanion_of_split lineRowMarks lineRowSchur

end SkewRibbonRecognition
