-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/Preprocessing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/Preprocessing.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/Preprocessing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.LowerLanding
import SkewGluing.FoldSupplied.Lift
import SkewRibbonRecognition.Reduction.SmallSpan
import SkewRibbonRecognition.Comparison.Defs
import SkewRibbonRecognition.Reduction.OrdinaryTransfer

/-!
# The aligned exit of the preprocessing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "The remaining geometric domain" (`sec:reduction`, `rt:preprocessing`): "If
\(r\mid Q\), apply the complete aligned theorem to the actual finer chart and the actual upper mark.
It gives a proper period-\(r\) chart of the original parent ... This contradicts the original source
minimum."

A source-minimal chart of `F` whose inner `E` has a proper legal chart `ψ` of strictly smaller
period dividing the period of the chart cannot exist: the aligned composition lifts `ψ` to a proper
legal chart of `F` of the smaller period, whose score is strictly smaller.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied

/-- **The aligned exit.** -/
theorem aligned_exit {F : Diagram} {χ ψ : Chart} (hχ : χ.IsSourceMinimal F)
    (hψ : ψ.IsProperLegal) (hE : ψ.IsChartOf χ.ω.E) (hdvd : ψ.period ∣ χ.period)
    (hlt : ψ.period < χ.period) : False := by
  obtain ⟨χ', μ, γ, t, h1, h2, -, h4, -⟩ := exists_lifted_chart hχ.1 hψ hχ.2.1 hE hdvd
  have hpψ : 0 < ψ.period := hψ.2.2.2.period_pos
  have hdvd' : ψ.period.toNat ∣ χ.period.toNat := by
    have h1 : ((ψ.period.toNat : ℕ) : ℤ) = ψ.period := Int.toNat_of_nonneg hpψ.le
    have h2 : ((χ.period.toNat : ℕ) : ℤ) = χ.period :=
      Int.toNat_of_nonneg (by omega)
    rw [← h1, ← h2] at hdvd
    exact_mod_cast hdvd
  have hlt' : ψ.period.toNat < χ.period.toNat := by omega
  have e1 : χ'.score = SkewGluing.score (span F) χ'.period.toNat := h1.score_eq h2
  have e2 : χ.score = SkewGluing.score (span F) χ.period.toNat := hχ.1.score_eq hχ.2.1
  have hle : χ.score ≤ χ'.score := hχ.2.2 χ' h1 h2
  rw [e1, e2, h4] at hle
  exact absurd hle (not_le.mpr (score_lt_of_dvd hdvd' hlt'))

/-! ### The three geometric inputs of the appendix, with the paper's statements -/

/-- **`rt:wide`.**  Let `E = V ∘_μ J` be a proper chart with period `r`, width `v`.  If `E` carries a
legal upper mark of width `w > r`, period `Q > w` and `r ∤ Q`, then either `E` has a proper legal
chart of period `g = gcd(r, Q)` and width `v mod g` with strictly smaller score than `(v, r + v)`,
or the finer inner `J` is a literal line. -/
def RtWide : Prop :=
  ∀ (μ ω : MarkedInner) (V : Diagram), (⟨V, μ⟩ : Chart).IsProperLegal → ω.IsLegal →
    ω.E = μ.compose V → μ.period < ω.width → ¬ μ.period ∣ ω.period →
    (∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (μ.compose V) ∧
        ψ.period = Int.gcd μ.period ω.period ∧ ψ.ω.width = μ.width % Int.gcd μ.period ω.period ∧
        ψ.score < (⟨V, μ⟩ : Chart).score) ∨
      LineInner μ

/-- **`rt:boundary`.**  Under the notation of `rt:wide`, suppose `w = r` and `r ∤ Q`.  A mixed finer
cannot carry the upper mark.  A positive ordinary finer is either a literal line or has a proper
empty-overlap chart on `E` with strictly better score.  (An empty finer has `v = 0`, hence
`Q = (M - 1) r` and `r ∣ Q`.) -/
def RtBoundary : Prop :=
  ∀ (μ ω : MarkedInner) (V : Diagram), (⟨V, μ⟩ : Chart).IsProperLegal → ω.IsLegal →
    ω.E = μ.compose V → ω.width = μ.period → ¬ μ.period ∣ ω.period →
    ¬ μ.case.IsMixed ∧
      (μ.W ≠ ∅ → LineInner μ ∨ ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (μ.compose V) ∧
        ψ.score < (⟨V, μ⟩ : Chart).score)

/-- **`rt:line-finer`.**  In the landing of `rt:lower-landing`, after the original outer has been
reduced to a domino, suppose the common finer inner is a line.  The original whole parents are in
the prescribed marked fiber, or an actual proper chart on a held source or on both original whole
parents has strictly smaller score. -/
def RtLineFiner : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    χ.D.card = 2 → ¬ (χ.ω.compose (oppositeDomino χ.D)).card < F.card →
    ∀ (η₂ μ : MarkedInner) (V V' : Diagram), (η₂ = ψ.ω ∨ η₂ = ψ.ω.rotate) →
      (⟨V, μ⟩ : Chart).IsSourceMinimal χ.ω.E → (⟨V', μ⟩ : Chart).IsSourceMinimal η₂.E →
      cellSchur V = cellSchur V' → LineInner μ → ¬ μ.period ∣ χ.period →
      MainFiber H χ ∨
        (∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf χ.ω.E ∧
          χ'.score < (⟨V, μ⟩ : Chart).score) ∨
        (∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf η₂.E ∧
          χ'.score < (⟨V', μ⟩ : Chart).score) ∨
        ((∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf F ∧ χ'.score < χ.score) ∧
          ∃ ψ' : Chart, ψ'.IsProperLegal ∧ ψ'.IsChartOf H ∧ ψ'.score < ψ.score)

/-- A rotation or translation of the second source onto the first gives the prescribed fiber. -/
theorem mainFiber_of_second_source {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) {η₂ : MarkedInner}
    (hη : η₂ = ψ.ω ∨ η₂ = ψ.ω.rotate) {s : ℤ × ℤ} (hs : η₂.E = translate s χ.ω.E) :
    MainFiber H χ := by
  apply literal_mainFiber h hp
  rcases hη with rfl | rfl
  · exact Or.inl ⟨s, hs⟩
  · right
    refine ⟨-s, ?_⟩
    have : ψ.ω.E = SkewGluing.rotate ψ.ω.rotate.E := by
      change ψ.ω.E = SkewGluing.rotate (SkewGluing.rotate ψ.ω.E)
      exact SkewGluing.rotate_rotate.symm
    rw [this, hs, rotate_translate_eq]

/-- **`rt:preprocessing`.**  Under the hypotheses of `thm:recognition` and equal periods, either the
prescribed-fiber conclusion holds, or the landing of `rt:lower-landing` is a `LandingData` with
`3 ≤ M`, `V' ≠ V` up to translation, `0 ≤ w < r`, `w ≠ v`, `J` not a line, and original width
`w`; the sources are `E` and `U` up to translation. -/
theorem preprocessing {n : ℕ} {F H : Diagram} {χ ψ : Chart} (h : OriginalCharts n F H χ ψ)
    (hp : χ.period = ψ.period) (hW : RtWide) (hB : RtBoundary) (hL : RtLineFiner) :
    MainFiber H χ ∨ ∃ (L : Comparison.LandingData) (t t' : ℤ × ℤ) (η₂ : MarkedInner),
      (η₂ = ψ.ω ∨ η₂ = ψ.ω.rotate) ∧ χ.ω.E = translate t L.E ∧ η₂.E = translate t' L.U ∧
      L.w = χ.ω.width ∧ ¬ LineInner L.μ := by
  classical
  by_cases hmf : MainFiber H χ
  · exact Or.inl hmf
  right
  have hχ := h.properF
  have hωl : χ.ω.IsLegal := hχ.2.2.2
  -- the outer has exactly two cells, with a non-smaller opposite probe
  have hD2 : χ.D.card = 2 := by
    by_contra hne
    exact hmf (dominoProbeLarge n F H χ ψ h hp (by have := hχ.2.1; omega))
  have harea : ¬ (χ.ω.compose (oppositeDomino χ.D)).card < F.card :=
    fun hlt => hmf (dominoProbeSmall n F H χ ψ h hp hD2 hlt)
  obtain ⟨η₂, μ, V, V', hη, hVmin, hV'min, hs⟩ := lower_landing h hp hmf
  have hψV := hVmin.1
  have hψV' := hV'min.1
  obtain ⟨t0, ht0⟩ := hVmin.2.1
  obtain ⟨t1, ht1⟩ := hV'min.2.1
  have hμl : μ.IsLegal := hψV.2.2.2
  have hVc : IsConnectedSkew V := hψV.1
  have hV'c : IsConnectedSkew V' := hψV'.1
  have hV2 : 2 ≤ V.card := hψV.2.1
  -- a literal coarse pair gives the prescribed fiber
  have hlit : ¬ ∃ t : ℤ × ℤ, V' = translate t V := by
    rintro ⟨t, ht⟩
    apply hmf
    refine mainFiber_of_second_source h hp hη (s := t1 + (μ.outerShift t + -t0)) ?_
    have e1 : μ.compose V = translate (-t0) χ.ω.E := by
      have : χ.ω.E = translate t0 (μ.compose V) := ht0
      rw [this, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    have e2 : μ.compose V' = translate (μ.outerShift t) (μ.compose V) := by
      rw [ht]; exact MarkedInner.compose_translate_outer t hVc.2.1 μ
    have e3 : η₂.E = translate t1 (μ.compose V') := ht1
    rw [e3, e2, e1, SkewGluing.translate_translate, SkewGluing.translate_translate, add_assoc]
  have hspan3 : 3 ≤ span V := by
    by_contra hlt
    exact hlit (eq_translate_of_span_le_two hVc hV'c (by omega) hV2 hs)
  -- the numerics of the span
  have hper := hωl.period_pos
  have hrpos := hμl.period_pos
  have hwlt : (χ.ω.width : ℤ) < χ.ω.period := hωl.2.2.1.2
  have hS1 : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hωl.1.span_eq
  have hS2 : (span χ.ω.E : ℤ) = (span V : ℤ) * μ.period + μ.width := by
    have e : χ.ω.E = translate t0 (μ.compose V) := ht0
    rw [e, span_translate]
    exact MarkedInner.span_compose hVc hμl
  have hM3 : (3 : ℤ) ≤ span V := by exact_mod_cast hspan3
  have hQeq : (χ.period : ℤ) = χ.ω.period := rfl
  -- no divisibility of the original period by the finer period
  have hnd : ¬ μ.period ∣ χ.period := by
    intro hdvd
    have hpos : 0 < χ.period := hper
    have hle : μ.period ≤ χ.period := Int.le_of_dvd hpos hdvd
    have hlt : μ.period < χ.period := by
      rcases lt_or_eq_of_le hle with h1 | h1
      · exact h1
      · exfalso
        have hw0 : (0 : ℤ) ≤ χ.ω.width := by positivity
        have hv0 : (0 : ℤ) ≤ μ.width := by positivity
        nlinarith
    exact aligned_exit h.minF hψV hVmin.2.1 hdvd hlt
  -- a line finer
  by_cases hline : LineInner μ
  · exfalso
    rcases hL n F H χ ψ h hp hD2 harea η₂ μ V V' hη hVmin hV'min hs hline hnd with
      hm | ⟨χ', h1, h2, h3⟩ | ⟨χ', h1, h2, h3⟩ | ⟨⟨χ', h1, h2, h3⟩, -⟩
    · exact hmf hm
    · exact absurd (hVmin.2.2 χ' h1 h2) (not_le.mpr h3)
    · exact absurd (hV'min.2.2 χ' h1 h2) (not_le.mpr h3)
    · exact absurd (h.minF.2.2 χ' h1 h2) (not_le.mpr h3)
  -- the original upper width is below the finer period
  have hwr : (χ.ω.width : ℤ) < μ.period := by
    by_contra hge
    push Not at hge
    have hωt : (χ.ω.translate (-t0)).IsLegal := MarkedInner.isLegal_translate _ hωl
    have hEt : (χ.ω.translate (-t0)).E = μ.compose V := by
      have e : χ.ω.E = translate t0 (μ.compose V) := ht0
      change translate (-t0) χ.ω.E = _
      rw [e, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    have hmin' : ∀ χ' : Chart, χ'.IsProperLegal → χ'.IsChartOf (μ.compose V) →
        (⟨V, μ⟩ : Chart).score ≤ χ'.score := by
      intro χ' h1 h2
      refine hVmin.2.2 χ' h1 ?_
      have e : χ.ω.E = translate t0 (μ.compose V) := ht0
      rw [e, Chart.isChartOf_translate_iff]; exact h2
    have hndt : ¬ μ.period ∣ (χ.ω.translate (-t0)).period := by
      rw [MarkedInner.period_translate]; exact hnd
    rcases lt_or_eq_of_le hge with hgt | heq
    · rcases hW μ (χ.ω.translate (-t0)) V hψV hωt hEt (by
          rw [MarkedInner.width_translate]; exact hgt) hndt with
        ⟨ψ', h1, h2, -, -, h5⟩ | hl
      · exact absurd (hmin' ψ' h1 h2) (not_le.mpr h5)
      · exact hline hl
    · have hcast : (χ.ω.translate (-t0)).width = μ.period := by
        rw [MarkedInner.width_translate]
        have : (χ.ω.width : ℤ) = μ.period := heq.symm
        exact_mod_cast this
      have hb := hB μ (χ.ω.translate (-t0)) V hψV hωt hEt (by rw [MarkedInner.width_translate]; exact_mod_cast heq.symm) hndt
      have hWne : μ.W ≠ ∅ := by
        intro hWe
        have hv0 : μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hWe
        apply hnd
        have : (χ.period : ℤ) = (span V - 1) * μ.period := by
          rw [hQeq]; rw [hv0] at hS2; push_cast at hS2
          nlinarith
        exact ⟨span V - 1, by linarith⟩
      rcases hb.2 hWne with hl | ⟨ψ', h1, h2, h5⟩
      · exact hline hl
      · exact absurd (hmin' ψ' h1 h2) (not_le.mpr h5)
  have hwv : χ.ω.width ≠ μ.width := by
    intro heq
    apply hnd
    refine ⟨span V, ?_⟩
    rw [hQeq]
    rw [heq] at hS1
    linarith
  have hnL : ¬ ∃ t : ℤ × ℤ, V' = translate t V := hlit
  have hmin_main : (⟨V, μ⟩ : Chart).IsSourceMinimal (μ.compose V) := by
    have e : χ.ω.E = translate t0 (μ.compose V) := ht0
    have := hVmin
    rw [e, Chart.isSourceMinimal_translate_iff] at this
    exact this
  exact ⟨⟨μ, V, V', χ.ω.width, hμl, hVc, hV'c, hspan3, span_eq_of_cellSchur_eq hVc hV'c hs, hs,
    (fun t ht => hlit ⟨t, ht⟩), hmin_main, hwr, hwv⟩, t0, t1, η₂, hη, ht0, ht1, rfl, hline⟩

end SkewRibbonRecognition

namespace SkewRibbonRecognition

open SkewGluing

/-- **The full upper mark transfers along the landing.**  At a landing, the southwest-normalized
sources `E = V ∘_μ J` and `U = V' ∘_μ J` carry the same legal marks of every width below the finer
period, with the same cells, displacement and attachment case, in all four attachment cases of
`μ`. -/
theorem Comparison.LandingData.mark_transfer (L : Comparison.LandingData) {u : ℕ}
    (hu : (u : ℤ) < L.μ.period) (W : Diagram) (v : ℤ × ℤ) (cs : AttachCase) (hW : span W = u) :
    (MarkedInner.mk (SkewGluing.normalize L.E) W v cs).IsLegal ↔
      (MarkedInner.mk (SkewGluing.normalize L.U) W v cs).IsLegal :=
  L.legal.legal_transfer_of_cellSchur_eq L.connV L.connV' L.schur_eq (by have := L.span_ge; omega)
    hu W v cs hW

/-- **`rt:preprocessing`, with the transferred upper mark.**  In the landing branch of
`preprocessing`, the original upper mark of `F`, carried to the southwest-normalized `E`, is also a
legal mark of the southwest-normalized `U`, with the same cells, displacement and attachment case:
"the same actual full upper mark ... on `E, U`". -/
theorem preprocessing_transfer {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) (hW : RtWide) (hB : RtBoundary)
    (hL : RtLineFiner) :
    MainFiber H χ ∨ ∃ (L : Comparison.LandingData) (t t' : ℤ × ℤ) (η₂ : MarkedInner),
      (η₂ = ψ.ω ∨ η₂ = ψ.ω.rotate) ∧ χ.ω.E = translate t L.E ∧ η₂.E = translate t' L.U ∧
      L.w = χ.ω.width ∧ ¬ LineInner L.μ ∧
      (χ.ω.translate (-(sw L.E) - t)).E = SkewGluing.normalize L.E ∧
      (MarkedInner.mk (SkewGluing.normalize L.U) (χ.ω.translate (-(sw L.E) - t)).W χ.ω.v
        χ.ω.case).IsLegal := by
  rcases preprocessing h hp hW hB hL with hf | ⟨L, t, t', η₂, hη, hE, hU, hw, hline⟩
  · exact Or.inl hf
  right
  have hE0 : (χ.ω.translate (-(sw L.E) - t)).E = SkewGluing.normalize L.E := by
    rw [MarkedInner.translate_E, hE, translate_translate]
    unfold SkewGluing.normalize
    congr 1
    abel
  refine ⟨L, t, t', η₂, hη, hE, hU, hw, hline, hE0, ?_⟩
  have hl : (χ.ω.translate (-(sw L.E) - t)).IsLegal :=
    MarkedInner.isLegal_translate _ h.properF.2.2.2
  have hwr : ((χ.ω.translate (-(sw L.E) - t)).width : ℤ) < L.μ.period := by
    rw [MarkedInner.width_translate, ← hw]; exact L.w_lt
  have key := (L.mark_transfer hwr _ χ.ω.v χ.ω.case rfl).mp
  apply key
  have e : χ.ω.translate (-(sw L.E) - t) = MarkedInner.mk (SkewGluing.normalize L.E)
      (χ.ω.translate (-(sw L.E) - t)).W χ.ω.v χ.ω.case := by
    rw [← hE0]; rfl
  rw [← e]
  exact hl

end SkewRibbonRecognition
