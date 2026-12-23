-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineAntitranspose.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineAntitranspose.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineAntitranspose.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineTail
import SkewRibbonRecognition.Reduction.ProbeSmall

/-!
# A vertical line finer, made horizontal

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`): "Use `rt:transports` to make the finer
horizontal."

`lineFinerSetting_at`: whole antitransposition of both original charts and of the finer charts
carries the setting of `rt:line-finer` to the setting of the antitransposed pair, with a horizontal
finer when the original finer is vertical.  The coarse conclusion `V' = V` or `V' = V*` returns
along the same antitransposition, so `LineFinerCoarse` follows from its horizontal case
(`lineFinerCoarse_of_row`, `lineFinerCoarse_of_tail`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewRibbonPeriod

/-- The antitransposed mark of `atChart`. -/
noncomputable def atMark (ω : MarkedInner) : MarkedInner := by
  classical
  exact if ω.W = ∅ then emptyMarkH (antitranspose ω.E) else ω.anti

theorem atChart_eq (χ : Chart) : atChart χ = ⟨atOuter χ χ.D, atMark χ.ω⟩ := by
  unfold atChart atOuter atMark; split_ifs <;> rfl

theorem atOuter_mk (V V' : Diagram) (μ : MarkedInner) (A : Diagram) :
    atOuter (⟨V, μ⟩ : Chart) A = atOuter (⟨V', μ⟩ : Chart) A := rfl

theorem card_compose_translate (ω : MarkedInner) (t : ℤ × ℤ) {X : Diagram} (hX : X.Nonempty) :
    (ω.compose (translate t X)).card = (ω.compose X).card := by
  rw [MarkedInner.compose_translate_outer t hX ω, card_translate]

theorem not_isRowDiagram_antitranspose_rowCells (t : ℤ × ℤ) :
    ¬ IsRowDiagram (translate t (antitranspose (rowCells 0 2))) := by
  rintro ⟨r, hr⟩
  rw [antitranspose_rowTwo] at hr
  have h1 := hr (t + (0, 0)) (by rw [mem_translate]; simp)
  have h2 := hr (t + (-1, 0)) (by rw [mem_translate]; simp)
  simp at h1 h2; omega

theorem isRowDiagram_translate_rowCells (t : ℤ × ℤ) : IsRowDiagram (translate t (rowCells 0 2)) := by
  refine ⟨t.1, fun x hx => ?_⟩
  rw [mem_translate, rowTwo_eq] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub,
    Prod.snd_sub] at hx
  omega

theorem col2_eq : col2 = translate (1, 0) (antitranspose (rowCells 0 2)) := by
  ext ⟨a, b⟩
  rw [mem_translate, antitranspose_rowTwo]
  simp only [col2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk_sub_mk]
  omega

theorem row2_eq' : Comparison.row2 = translate 0 (rowCells 0 2) := by
  rw [SkewGluing.translate_zero, rowTwo_eq]; rfl

/-- The opposite domino of the antitransposed domino is a translate of the antitransposed opposite
domino. -/
theorem oppositeDomino_antitranspose {D : Diagram} (hD : IsDomino D) :
    ∃ s, oppositeDomino (antitranspose D) = translate s (antitranspose (oppositeDomino D)) := by
  obtain ⟨t, rfl | rfl⟩ := hD
  · have h1 : oppositeDomino (translate t (rowCells 0 2)) = col2 := by
      unfold oppositeDomino; rw [if_pos (isRowDiagram_translate_rowCells t)]
    have h2 : oppositeDomino (antitranspose (translate t (rowCells 0 2))) = Comparison.row2 := by
      unfold oppositeDomino
      rw [antitranspose_translate, if_neg (not_isRowDiagram_antitranspose_rowCells _)]
    refine ⟨(0, 1), ?_⟩
    rw [h1, h2, col2_eq, antitranspose_translate, antitranspose_antitranspose,
      SkewGluing.translate_translate, rowTwo_eq]
    ext ⟨a, b⟩
    rw [mem_translate]
    simp [Comparison.row2, atVec]
  · have h1 : oppositeDomino (translate t (antitranspose (rowCells 0 2))) = Comparison.row2 := by
      unfold oppositeDomino; rw [if_neg (not_isRowDiagram_antitranspose_rowCells t)]
    have h2 : oppositeDomino (antitranspose (translate t (antitranspose (rowCells 0 2)))) =
        col2 := by
      unfold oppositeDomino
      rw [antitranspose_translate, antitranspose_antitranspose,
        if_pos (isRowDiagram_translate_rowCells _)]
    refine ⟨(1, 0), ?_⟩
    rw [h1, h2, col2_eq, row2_eq', SkewGluing.translate_zero]

theorem isDomino_nonempty {D : Diagram} (hD : IsDomino D) : D.Nonempty := by
  obtain ⟨t, rfl | rfl⟩ := hD
  · exact ⟨t + (0, 0), by rw [mem_translate, rowTwo_eq]; simp⟩
  · exact ⟨t + (0, 0), by rw [mem_translate, antitranspose_rowTwo]; simp⟩

theorem isConnectedSkew_oppositeDomino (D : Diagram) : IsConnectedSkew (oppositeDomino D) := by
  unfold oppositeDomino
  split_ifs
  · obtain ⟨t, h | h⟩ := isDomino_col2
    · rw [h]; exact (isConnectedSkew_translate_iff t).mpr (isConnectedSkew_rowCells (by norm_num))
    · rw [h]
      exact (isConnectedSkew_translate_iff t).mpr
        (isConnectedSkew_antitranspose (isConnectedSkew_rowCells (by norm_num)))
  · rw [row2_eq', SkewGluing.translate_zero]; exact isConnectedSkew_rowCells (by norm_num)

/-- The opposite-domino probe has the same area after whole antitransposition. -/
theorem card_probe_at {χ : Chart} (hχ : χ.IsProperLegal) (hD : IsDomino χ.D) :
    ((atChart χ).ω.compose (oppositeDomino (atChart χ).D)).card =
      (χ.ω.compose (oppositeDomino χ.D)).card := by
  have hO := isConnectedSkew_oppositeDomino χ.D
  have key : ((atChart χ).ω.compose (atOuter χ (oppositeDomino χ.D))).card =
      (χ.ω.compose (oppositeDomino χ.D)).card := by
    rw [atChart_compose hχ.2.2.2 hO, card_antitranspose]
  rw [← key, atChart_D]
  unfold atOuter
  split_ifs
  · obtain ⟨s, hs⟩ := oppositeDomino_antitranspose hD
    rw [hs, card_compose_translate _ _ ((antitranspose_nonempty_iff).mpr hO.2.1)]
  · rfl

/-- **The setting of `rt:line-finer`, antitransposed.** -/
theorem lineFinerSetting_at {n : ℕ} {F H : Diagram} {χ ψ : Chart} {η₂ μ : MarkedInner}
    {V V' : Diagram} (hset : LineFinerSetting n F H χ ψ η₂ μ V V') :
    ∃ η₂' : MarkedInner, η₂'.E = antitranspose η₂.E ∧
      LineFinerSetting n (antitranspose F) (antitranspose H) (atChart χ) (atChart ψ) η₂'
        (atMark μ) (atOuter (⟨V, μ⟩ : Chart) V) (atOuter (⟨V, μ⟩ : Chart) V') := by
  obtain ⟨h, hp, hD2, harea, hη, hVmin, hV'min, hs, hline, hnd, hlit⟩ := hset
  have hχ := h.properF
  have hDom : IsDomino χ.D := ribbon_two_isDomino h.ribbon hD2
  have hμ : (⟨V, μ⟩ : Chart).IsProperLegal := hVmin.1
  have hμ' : (⟨V', μ⟩ : Chart).IsProperLegal := hV'min.1
  have e1 : atChart (⟨V, μ⟩ : Chart) = ⟨atOuter (⟨V, μ⟩ : Chart) V, atMark μ⟩ := atChart_eq _
  have e2 : atChart (⟨V', μ⟩ : Chart) = ⟨atOuter (⟨V, μ⟩ : Chart) V', atMark μ⟩ := atChart_eq _
  have hmin := isSourceMinimal_atChart hVmin
  have hmin' := isSourceMinimal_atChart hV'min
  rw [e1] at hmin
  rw [e2] at hmin'
  have hqμ : (atMark μ).period = μ.period := by
    have := period_atChart hμ; rw [e1] at this; exact this
  have hEμ : (atMark μ).E = antitranspose μ.E := by
    have := atChart_E (χ := (⟨V, μ⟩ : Chart)); rw [e1] at this; exact this
  have hqχ := period_atChart hχ
  have hqψ := period_atChart h.properH
  have hEχ : (atChart χ).ω.E = antitranspose χ.ω.E := atChart_E
  refine ⟨if η₂ = ψ.ω then (atChart ψ).ω else (atChart ψ).ω.rotate, ?_, ?_⟩
  · split_ifs with he
    · rw [he]; exact atChart_E
    · have := atChart_rotate_E ψ
      rcases hη with rfl | rfl
      · exact absurd rfl he
      · exact this
  refine ⟨originalCharts_at h, by rw [hqχ, hqψ]; exact hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [atChart_D, atOuter_card]; exact hD2
  · rw [card_probe_at hχ hDom, card_antitranspose]; exact harea
  · split_ifs with he
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [hEχ]; exact hmin
  · split_ifs with he
    · rw [atChart_E, ← he]; exact hmin'
    · rcases hη with rfl | rfl
      · exact absurd rfl he
      · change (⟨_, atMark μ⟩ : Chart).IsSourceMinimal (atChart ψ).rotate.ω.E
        rw [atChart_rotate_E]; exact hmin'
  · unfold atOuter
    split_ifs
    · rw [cellSchur_antitranspose, cellSchur_antitranspose, hs]
    · exact hs
  · unfold LineInner; rw [hEμ]; exact lineDiagram_antitranspose hline
  · rw [hqμ, hqχ]; exact hnd
  · rintro ⟨t, ht⟩
    apply hlit
    unfold atOuter at ht
    split_ifs at ht
    · refine ⟨atVec t, ?_⟩
      have := congrArg antitranspose ht
      rwa [antitranspose_antitranspose, antitranspose_translate, antitranspose_antitranspose]
        at this
    · exact ⟨t, ht⟩

/-- `rt:line-finer`, `g = 1`, the coarse statement for a horizontal finer. -/
def LineFinerCoarseRow : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (η₂ μ : MarkedInner) (V V' : Diagram),
    LineFinerSetting n F H χ ψ η₂ μ V V' → Int.gcd μ.period χ.period = 1 →
    IsRowDiagram μ.E →
    (∃ t, V' = SkewGluing.translate t V) ∨
      ∃ t, V' = SkewGluing.translate t (SkewGluing.rotate V)

/-- **`LineFinerCoarse` from its horizontal case**, by whole antitransposition. -/
theorem lineFinerCoarse_of_row (hR : LineFinerCoarseRow) : LineFinerCoarse := by
  intro n F H χ ψ η₂ μ V V' hset hg
  have hline := hset.2.2.2.2.2.2.2.2.1
  rcases hline with hrow | hcol
  · exact hR n F H χ ψ η₂ μ V V' hset hg hrow
  obtain ⟨η₂', -, hset'⟩ := lineFinerSetting_at hset
  have hμ : (⟨V, μ⟩ : Chart).IsProperLegal := hset.2.2.2.2.2.1.1
  have hqμ : (atMark μ).period = μ.period := by
    have := period_atChart hμ; rw [atChart_eq] at this; exact this
  have hEμ : (atMark μ).E = antitranspose μ.E := by
    have := atChart_E (χ := (⟨V, μ⟩ : Chart)); rw [atChart_eq] at this; exact this
  have hres := hR _ _ _ _ _ _ _ _ _ hset'
    (by rw [hqμ, period_atChart hset.1.properF]; exact hg)
    (by rw [hEμ]; exact isRowDiagram_antitranspose hcol)
  unfold atOuter at hres
  split_ifs at hres
  · rcases hres with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine Or.inl ⟨atVec t, ?_⟩
      have := congrArg antitranspose ht
      rwa [antitranspose_antitranspose, antitranspose_translate, antitranspose_antitranspose]
        at this
    · refine Or.inr ⟨atVec t, ?_⟩
      have := congrArg antitranspose ht
      rwa [antitranspose_antitranspose, antitranspose_translate, antitranspose_rotate,
        antitranspose_antitranspose] at this
  · exact hres

end SkewRibbonRecognition
