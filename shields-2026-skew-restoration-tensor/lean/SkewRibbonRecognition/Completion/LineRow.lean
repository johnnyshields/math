-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineRow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineNegative
import SkewRibbonRecognition.Completion.LineAntitranspose
import SkewRibbonRecognition.Comparison.TwoCopyWords
import SkewRibbonRecognition.Comparison.RowMark

/-!
# A horizontal line finer: from the row companions to the coarse pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`, the case `g = 1`).

`LineRowCompanion` is the geometric content of the first two paragraphs of the proof: at a
horizontal finer the actual upper marks of `E` and of the mate source are literal rows `Row_w`
of case (a) (`IsRowMark`), and equality for either actual selector, with `s_E = s_U`, gives
equality of the row companions `s_{Row₂ ∘ E} = s_{Row₂ ∘ U}` (`rt:line-companion`).

From it everything else is proved here:

* the finer is a placed row mark `Row_{r+v}`, so `E` and `U` have the row-inflated profiles
  `P.lift s`, `P'.lift s` of the coarse profiles (`cellProfile_inner_of_row`);
* `ph:rectangular-splice` (`cellSchur_twoCopy_of_rowMark`) turns the row companions into the
  global scalars `𝒢_Q` at `Q = S - w`, the period of the upper mark, with `r ∤ Q`;
* every restored raw letter `h_{Q+v-rk}` is positive, since the last row of `E` covers its end
  copy of `Row_w` (`restored_pos`);
* `groups_eq_of_globalScalar_lift` gives every group `W_q`, and the grouped decks, Dodgson's
  identity and boundary reconstruction give `V' = V` or `V' = V*` (`lineFinerCoarseRow`).

`lineFinerCoarse_of_companion` adds the vertical finer by whole antitransposition, and
`lineFinerDeck_of_companion` the prescribed fiber.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison LineTail

/-- **`rt:line-finer`, `g = 1`, the row companions.**  At a horizontal finer the actual upper marks
of `E` and of the mate source are literal rows of case (a), and their row companions have equal
Schur functions (`rt:line-companion` with the selector equality). -/
def LineRowCompanion : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (η₂ μ : MarkedInner) (V V' : Diagram),
    LineFinerSetting n F H χ ψ η₂ μ V V' → Int.gcd μ.period χ.period = 1 →
    IsRowDiagram μ.E →
    IsRowMark χ.ω ∧ χ.ω.case = .a ∧ IsRowMark η₂ ∧ η₂.case = .a ∧
      cellSchur (twoCopy χ.ω) = cellSchur (twoCopy η₂)

/-- The inner of a row-finer chart has the row-inflated profile of the outer. -/
theorem cellProfile_inner_of_row {μ : MarkedInner} {V E : Diagram} {s : RowShift} {u : ℤ × ℤ}
    (hs : μ.IsRowMark s u) (hV : IsConnectedSkew V) {t : ℤ × ℤ}
    (hE : E = SkewGluing.translate t (μ.compose V)) {k : ℕ} {P : Profile k}
    (hP : cellProfile V = ⟨k, P⟩) :
    IsConnectedSkew E ∧ cellProfile E = ⟨k, P.lift s⟩ := by
  obtain ⟨hc, hcp⟩ := hs.cellProfile_compose hV
  refine ⟨hE ▸ (isConnectedSkew_translate_iff t).mpr hc, ?_⟩
  rw [hE, cellProfile_translate hc, hcp, hP]

/-- **Every restored raw letter is positive.**  The last row of `E` covers its end copy of `Row_w`,
so the least label of the inflated profile is at least `w - S + 1`. -/
theorem restored_pos {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .a) (hrow : IsRowMark ω)
    {s : RowShift} {k : ℕ} {P : Profile k} (hP : cellProfile ω.E = ⟨k, P.lift s⟩) :
    0 < ((span ω.E : ℤ) - ω.width) + s.w + s.q * leastLabel P := by
  have hE : IsConnectedSkew ω.E := hl.1.1
  have hwin := endRows_of_rowMark hl hc hrow
  have hS : (span ω.E : ℤ) = (P.lift s).xi 0 := by
    have := span_eq_xi_zero hE; rw [hP] at this; exact this
  have hmem : (P.lift s).xi (Fin.last k) ∈ betaX ω.E :=
    (mem_betaX_profile hP _).mpr ⟨_, rfl⟩
  obtain ⟨h1, -, hX⟩ := (mem_betaX_iff_Xw hE _).mp hmem
  have hlast : (ω.width : ℤ) ≤ (P.lift s).xi (Fin.last k) := by
    by_contra hlt
    have := (hwin ((P.lift s).xi (Fin.last k)) (Or.inl ⟨by omega, by omega⟩)).1
    omega
  have hr := (P.lift s).xi_sub_zeta 0
  have hr0 := (P.lift s).r_pos 0
  rw [Profile.xi_lift, Profile.zeta_lift] at hr
  rw [Profile.xi_lift] at hS hlast
  unfold leastLabel
  have : (s.q : ℤ) * (P.xi (Fin.last k) - P.zeta 0) =
      ((s.q : ℤ) * P.xi (Fin.last k)) - (s.q : ℤ) * P.zeta 0 := by ring
  omega

/-- **`rt:line-finer`, `g = 1`, horizontal finer**, from the row companions. -/
theorem lineFinerCoarseRow (hC : LineRowCompanion) : LineFinerCoarseRow := by
  intro n F H χ ψ η₂ μ V V' hset hg hrowμ
  obtain ⟨hrω, hcω, hrη, hcη, hsch⟩ := hC n F H χ ψ η₂ μ V V' hset hg hrowμ
  obtain ⟨h, hp, -, -, hη, hVmin, hV'min, hs, -, hnd, -⟩ := hset
  have hμ := hVmin.1
  have hV : IsConnectedSkew V := hμ.1
  have hV' : IsConnectedSkew V' := hV'min.1.1
  obtain ⟨s, u, hsμ⟩ := exists_isRowMark_of_row hμ.2.2.2 hrowμ hμ.2.2.1
  have hq : μ.period = s.q := hsμ.period
  have hlχ : χ.ω.IsLegal := h.properF.2.2.2
  have hlη : η₂.IsLegal := by
    rcases hη with rfl | rfl
    · exact h.properH.2.2.2
    · exact MarkedInner.isLegal_rotate h.properH.2.2.2
  have hQχ : (span χ.ω.E : ℤ) - χ.ω.width = χ.period := by
    have := (period_span hlχ).2; change _ = χ.ω.period; omega
  have hQη : (span η₂.E : ℤ) - η₂.width = χ.period := by
    have := (period_span hlη).2
    have hpη : η₂.period = χ.period := by
      rw [hp]; rcases hη with rfl | rfl
      · rfl
      · exact MarkedInner.period_rotate _
    omega
  have hQ : ¬ (s.q : ℤ) ∣ χ.period := by rw [← hq]; exact hnd
  refine coarse_of_tailInst hV hV' hs fun k P P' hP hP' => ?_
  refine tailInst_of_decks hV hV' hs hP hP' (decksInst_of_negative hV hV' hs hP hP' fun q _ => ?_)
  obtain ⟨t0, ht0⟩ := hVmin.2.1
  obtain ⟨t1, ht1⟩ := hV'min.2.1
  obtain ⟨hEc, hEP⟩ := cellProfile_inner_of_row hsμ hV ht0 hP
  obtain ⟨hUc, hUP⟩ := cellProfile_inner_of_row hsμ hV' ht1 hP'
  have h1 := cellSchur_twoCopy_of_rowMark hrω hlχ hcω hEc hEP
  have h2 := cellSchur_twoCopy_of_rowMark hrη hlη hcη hUc hUP
  rw [hQχ] at h1
  rw [hQη] at h2
  have hpos := restored_pos hlχ hcω hrω hEP
  have hpos' := restored_pos hlη hcη hrη hUP
  rw [hQχ] at hpos
  rw [hQη] at hpos'
  exact groups_eq_of_globalScalar_lift s hQ hpos hpos' (h1.symm.trans (hsch.trans h2)) q

/-- **`LineFinerCoarse`** from the row companions. -/
theorem lineFinerCoarse_of_companion (hC : LineRowCompanion) : LineFinerCoarse :=
  lineFinerCoarse_of_row (lineFinerCoarseRow hC)

/-- **`rt:line-finer`, `g = 1`**, from the row companions. -/
theorem lineFinerDeck_of_companion (hC : LineRowCompanion) : LineFinerDeck :=
  lineFinerDeck_of_coarse (lineFinerCoarse_of_companion hC)

end SkewRibbonRecognition
