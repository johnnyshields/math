-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/LowerLanding.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/LowerLanding.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/LowerLanding.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.LiteralCase
import SkewRibbonPeriod.Reduction.NonlineExit

/-!
# The actual common finer source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "The actual common finer source" (`sec:reduction`, `rt:lower-landing`).

Under the hypotheses of `thm:recognition`, either the prescribed-fiber conclusion already holds, or,
after a permitted whole rotation of the second chart, there are proper source-minimal charts
`E = V ∘_μ J` and `U = V' ∘_μ J` with `s_V = s_{V'}`, with the same literal inner `J` and the same
full legal mark `μ`.  The minimum is held on `E` and transported to `U`; none is imposed on `J`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod SkewGluing.MarkedInner

/-- Transport of the held minimum: a proper chart through the same mark with an outer of the same
function is source-minimal at any member of the class of the source-minimal chart. -/
theorem sourceMinimal_transport {P : Lambda} (hJ : JointAt P) {E W : Diagram} {χE : Chart}
    (hcE : connectedClass P E) (hcW : connectedClass P W) (hχE : χE.IsSourceMinimal E)
    {A : Diagram} (hA : IsConnectedSkew A) (hA2 : 2 ≤ A.card) (hAs : cellSchur A = cellSchur χE.D)
    {t : ℤ × ℤ} (hWt : W = translate t (χE.ω.compose A)) :
    (⟨A, χE.ω⟩ : Chart).IsSourceMinimal W := by
  obtain ⟨hT, -, hRI⟩ := hJ
  have hrE : HasProperChart E := ⟨χE, hχE.1, hχE.2.1⟩
  have hrW : HasProperChart W := hT ⟨E, hcE, hrE⟩ W hcW
  obtain ⟨χW, hχW⟩ := Chart.exists_isSourceMinimal (F := W) hrW
  have hkey := hRI E W hcE hcW hrE hrW χE χW hχE hχW
  have hper : χE.period = χW.period := key_period_eq hkey
  have hproper : (⟨A, χE.ω⟩ : Chart).IsProperLegal :=
    ⟨hA, hA2, hχE.1.2.2.1, hχE.1.2.2.2⟩
  have hchart : (⟨A, χE.ω⟩ : Chart).IsChartOf W := ⟨t, hWt⟩
  have hspan : span E = span W := span_eq_of_cellSchur_eq hcE.1 hcW.1 (hcE.2.trans hcW.2.symm)
  refine ⟨hproper, hchart, fun χ'' h1 h2 => ?_⟩
  have e1 : (⟨A, χE.ω⟩ : Chart).score = SkewGluing.score (span W)
      (⟨A, χE.ω⟩ : Chart).period.toNat := hproper.score_eq hchart
  have e2 : χE.score = SkewGluing.score (span E) χE.period.toNat := hχE.1.score_eq hχE.2.1
  have e3 : χW.score = SkewGluing.score (span W) χW.period.toNat := hχW.1.score_eq hχW.2.1
  have hle : χW.score ≤ χ''.score := hχW.2.2 χ'' h1 h2
  have : (⟨A, χE.ω⟩ : Chart).score = χW.score := by
    rw [e1, e3]
    have : (⟨A, χE.ω⟩ : Chart).period = χE.period := rfl
    rw [this, hper]
  rw [this]; exact hle

theorem inner_functions_eq {n : ℕ} {F H : Diagram} {χ ψ : Chart} (h : OriginalCharts n F H χ ψ)
    (hp : χ.period = ψ.period) : cellSchur χ.ω.E = cellSchur ψ.ω.E := by
  have hχ := h.properF
  have hψ := h.properH
  have cF := h.minF.2.1
  have cH := h.minH.2.1
  have hP : cellSchur χ.parent = cellSchur ψ.parent := by
    obtain ⟨t, ht⟩ := cF
    obtain ⟨t', ht'⟩ := cH
    have := h.schur
    rw [ht, ht', cellSchur_translate, cellSchur_translate] at this
    exact this
  have hcat := same_category hχ hψ cF cH h.schur hp
  by_cases hm : χ.ω.case.IsMixed
  · have hψrib : IsRibbon ψ.D := by
      have := equal_width_ribbon hχ hψ cF cH h.schur hp (ribbon_interior_empty h.ribbon)
      exact isRibbon_of_interior_empty hψ.1 this.2.2
    exact (mixed_readout hχ hψ hm (hcat.mp hm) h.ribbon hψrib hp hP).1
  · exact (ordinary_normalizer_eq hχ hψ hm (fun hh => hm (hcat.mpr hh)) hp hP).2.2

/-- **`rt:lower-landing`.** -/
theorem lower_landing {n : ℕ} {F H : Diagram} {χ ψ : Chart} (h : OriginalCharts n F H χ ψ)
    (hp : χ.period = ψ.period) (hnot : ¬ MainFiber H χ) :
    ∃ (η₂ μ : MarkedInner) (V V' : Diagram), (η₂ = ψ.ω ∨ η₂ = ψ.ω.rotate) ∧
      (⟨V, μ⟩ : Chart).IsSourceMinimal χ.ω.E ∧ (⟨V', μ⟩ : Chart).IsSourceMinimal η₂.E ∧
      cellSchur V = cellSchur V' := by
  have hχ := h.properF
  have hψ := h.properH
  have hωl : χ.ω.IsLegal := hχ.2.2.2
  have hηl : ψ.ω.IsLegal := hψ.2.2.2
  have hnl1 : ¬ ∃ τ : ℤ × ℤ, ψ.ω.E = translate τ χ.ω.E := fun hh =>
    hnot (literal_mainFiber h hp (Or.inl hh))
  have hnl2 : ¬ ∃ τ : ℤ × ℤ, ψ.ω.E = translate τ (SkewGluing.rotate χ.ω.E) := fun hh =>
    hnot (literal_mainFiber h hp (Or.inr hh))
  have hEU := inner_functions_eq h hp
  have hEc : IsConnectedSkew χ.ω.E := hωl.1.1
  have hUc : IsConnectedSkew ψ.ω.E := hηl.1.1
  have hEn : χ.ω.E.card < n := by
    have := (strict_area hχ).1
    obtain ⟨t, ht⟩ := h.minF.2.1
    rw [← h.area, ht, card_translate]; exact this
  have hJ := jointAt_of_below h.joint hEc hEn
  have hcE : connectedClass (cellSchur χ.ω.E) χ.ω.E := ⟨hEc, rfl⟩
  have hcU : connectedClass (cellSchur χ.ω.E) ψ.ω.E := ⟨hUc, hEU.symm⟩
  have hnotRot : ¬ RotationMates χ.ω.E ψ.ω.E := fun hh => hh.elim hnl1 hnl2
  obtain ⟨hT, hEx, -⟩ := hJ
  obtain ⟨F', hF'c, hF'r⟩ := hEx ⟨χ.ω.E, ψ.ω.E, hcE, hcU, hnotRot⟩
  have hrE : HasProperChart χ.ω.E := hT ⟨F', hF'c, hF'r⟩ _ hcE
  obtain ⟨χE, hχE⟩ := Chart.exists_isSourceMinimal (F := χ.ω.E) hrE
  have hlow := (lower_full_all h.joint hEc hEn).1 χE hχE ψ.ω.E
  obtain ⟨Fp, ⟨A, hA, hA2, hAs, hFp⟩, t', hUt⟩ := hlow.mp hcU
  rcases hFp with rfl | rfl
  · refine ⟨ψ.ω, χE.ω, χE.D, A, Or.inl rfl, hχE, ?_, hAs.symm⟩
    exact sourceMinimal_transport (jointAt_of_below h.joint hEc hEn) hcE hcU hχE hA hA2 hAs hUt
  · have hAne : A.Nonempty := hA.2.1
    have hrc : SkewGluing.rotate (χE.ω.rotate.compose A) = χE.ω.compose (SkewGluing.rotate A) := by
      have := MarkedInner.rotate_compose hAne χE.ω.rotate
      rw [MarkedInner.rotate_rotate] at this
      exact this.symm
    have hWt : SkewGluing.rotate ψ.ω.E = translate (-t') (χE.ω.compose (SkewGluing.rotate A)) := by
      rw [hUt, rotate_translate_eq, hrc]
    have hcW : connectedClass (cellSchur χ.ω.E) (SkewGluing.rotate ψ.ω.E) :=
      ⟨isConnectedSkew_rotate hUc, by rw [cellSchur_rotate]; exact hEU.symm⟩
    refine ⟨ψ.ω.rotate, χE.ω, χE.D, SkewGluing.rotate A, Or.inr rfl, hχE, ?_, ?_⟩
    · exact sourceMinimal_transport (jointAt_of_below h.joint hEc hEn) hcE hcW hχE
        (isConnectedSkew_rotate hA) (by rw [SkewGluing.Chart.card_rotate]; exact hA2)
        (by rw [cellSchur_rotate]; exact hAs) hWt
    · rw [cellSchur_rotate]; exact hAs.symm

end SkewRibbonRecognition
