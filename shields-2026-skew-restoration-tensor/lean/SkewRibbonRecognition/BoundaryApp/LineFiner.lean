-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/LineFiner.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/LineFiner.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/LineFiner.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.Preprocessing
import SkewRibbonRecognition.BoundaryApp.WideGcd

/-!
# A line finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`).

`rtLineFiner_of_branches` assembles `rt:line-finer` from its two branches past the literal case.
The literal case is proved here (`lineFiner_literal`): when the two coarse outers are translates,
a translation of the second source onto the first gives the prescribed fiber.  At
`g = gcd (r, Q) ≥ 2` with an upper width `w ≥ r`, the residue fold of the finer under the upper mark
(`wide_gcd`) improves the minimum held on `E` (`lineFiner_wide`).  This covers the
paper's case `m = 1`, where the coarse diagram is a row, determined literally by its Schur function
(`eq_translate_of_cellSchur_eq_of_isLine`).  The two remaining branches are stated with the
paper's statements:

* `LineFinerGcd`: at `g = gcd (r, Q) > 1` and `w < r` the row-inflation construction gives proper
  charts of both original whole parents of score `(t, g + t) < (w, S)` (proved as
  `lineFinerGcd`);
* `LineFinerDeck`: at `g = 1` the complete grouped cofactor deck, Dodgson's identity and the
  boundary-reconstruction theorem give `V' = V` or `V' = V*`, and composition rotation of the
  self-reflecting line inner puts the original mate in its prescribed fiber.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- The common hypotheses of the branches of `rt:line-finer`, past the literal case. -/
def LineFinerSetting (n : ℕ) (F H : Diagram) (χ ψ : Chart) (η₂ μ : MarkedInner)
    (V V' : Diagram) : Prop :=
  OriginalCharts n F H χ ψ ∧ χ.period = ψ.period ∧ χ.D.card = 2 ∧
    ¬ (χ.ω.compose (oppositeDomino χ.D)).card < F.card ∧ (η₂ = ψ.ω ∨ η₂ = ψ.ω.rotate) ∧
    (⟨V, μ⟩ : Chart).IsSourceMinimal χ.ω.E ∧ (⟨V', μ⟩ : Chart).IsSourceMinimal η₂.E ∧
    cellSchur V = cellSchur V' ∧ LineInner μ ∧ ¬ μ.period ∣ χ.period ∧
    ¬ ∃ t : ℤ × ℤ, V' = translate t V

/-- **`rt:line-finer`, `g > 1`.**  Every row flag of either original whole parent has residue
`t = v mod g` and every column flag residue zero; the literal row-inflation formula reconstructs
each whole parent through the same full marked `Row_{g+t}`, and both charts are proper with score
`(t, g + t) < (w, S)`. -/
def LineFinerGcd : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (η₂ μ : MarkedInner) (V V' : Diagram),
    LineFinerSetting n F H χ ψ η₂ μ V V' → 2 ≤ Int.gcd μ.period χ.period →
    (χ.ω.width : ℤ) < μ.period →
    (∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf F ∧ χ'.score < χ.score) ∧
      ∃ ψ' : Chart, ψ'.IsProperLegal ∧ ψ'.IsChartOf H ∧ ψ'.score < ψ.score

/-- **`rt:line-finer`, `g = 1`.**  The negative deck `rt:line-negative-deck`, connected
primality and the positive row degree recover the grouped source and native decks; Dodgson's
identity `rt:tail-product` and boundary reconstruction give `V' = V` or `V' = V*`; the line
inner, its full mark and the domino are self-reflecting, so the original mate lies in its
prescribed fiber. -/
def LineFinerDeck : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (η₂ μ : MarkedInner) (V V' : Diagram),
    LineFinerSetting n F H χ ψ η₂ μ V V' → Int.gcd μ.period χ.period = 1 → MainFiber H χ

/-- **`rt:line-finer`, the literal case.**  Translated coarse outers give the prescribed fiber. -/
theorem lineFiner_literal {n : ℕ} {F H : Diagram} {χ ψ : Chart} (h : OriginalCharts n F H χ ψ)
    (hp : χ.period = ψ.period) {η₂ μ : MarkedInner} {V V' : Diagram}
    (hη : η₂ = ψ.ω ∨ η₂ = ψ.ω.rotate) (hVmin : (⟨V, μ⟩ : Chart).IsSourceMinimal χ.ω.E)
    (hV'min : (⟨V', μ⟩ : Chart).IsSourceMinimal η₂.E) {t : ℤ × ℤ} (ht : V' = translate t V) :
    MainFiber H χ := by
  obtain ⟨t0, ht0⟩ := hVmin.2.1
  obtain ⟨t1, ht1⟩ := hV'min.2.1
  have hVc : IsConnectedSkew V := hVmin.1.1
  refine mainFiber_of_second_source h hp hη (s := t1 + (μ.outerShift t + -t0)) ?_
  have e1 : μ.compose V = translate (-t0) χ.ω.E := by
    have : χ.ω.E = translate t0 (μ.compose V) := ht0
    rw [this, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  have e2 : μ.compose V' = translate (μ.outerShift t) (μ.compose V) := by
    rw [ht]; exact MarkedInner.compose_translate_outer t hVc.2.1 μ
  have e3 : η₂.E = translate t1 (μ.compose V') := ht1
  rw [e3, e2, e1, SkewGluing.translate_translate, SkewGluing.translate_translate, add_assoc]

/-- **`rt:line-finer`, `g ≥ 2`, `w ≥ r`.**  The fold of the finer under the original upper mark
improves the minimum held on `E`. -/
theorem lineFiner_wide {χ : Chart} {μ : MarkedInner} {V : Diagram}
    (hχ : χ.IsProperLegal) (hVmin : (⟨V, μ⟩ : Chart).IsSourceMinimal χ.ω.E)
    (hnd : ¬ μ.period ∣ χ.period) (hg2 : 2 ≤ Int.gcd μ.period χ.period)
    (hrw : μ.period ≤ (χ.ω.width : ℤ)) :
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf χ.ω.E ∧ χ'.score < (⟨V, μ⟩ : Chart).score := by
  obtain ⟨t0, ht0⟩ := hVmin.2.1
  have e : χ.ω.E = translate t0 (μ.compose V) := ht0
  have hωt : (χ.ω.translate (-t0)).IsLegal := MarkedInner.isLegal_translate _ hχ.2.2.2
  have hEt : (χ.ω.translate (-t0)).E = μ.compose V := by
    change translate (-t0) χ.ω.E = _
    rw [e, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  obtain ⟨ψ, h1, h2, h3⟩ := wide_gcd hVmin.1 hωt hEt
    (by rw [MarkedInner.width_translate]; exact hrw)
    (by rw [MarkedInner.period_translate]; exact hnd)
    (by rw [MarkedInner.period_translate]; exact hg2)
  refine ⟨ψ, h1, ?_, h3⟩
  rw [e, Chart.isChartOf_translate_iff]; exact h2

/-- **`rt:line-finer`**, from its two branches past the literal case. -/
theorem rtLineFiner_of_branches (hG : LineFinerGcd) (hD : LineFinerDeck) : RtLineFiner := by
  intro n F H χ ψ h hp hD2 harea η₂ μ V V' hη hVmin hV'min hs hline hnd
  by_cases hlit : ∃ t : ℤ × ℤ, V' = translate t V
  · obtain ⟨t, ht⟩ := hlit
    exact Or.inl (lineFiner_literal h hp hη hVmin hV'min ht)
  have hset : LineFinerSetting n F H χ ψ η₂ μ V V' :=
    ⟨h, hp, hD2, harea, hη, hVmin, hV'min, hs, hline, hnd, hlit⟩
  have hq : 0 < μ.period := hVmin.1.2.2.2.period_pos
  by_cases hg : Int.gcd μ.period χ.period = 1
  · exact Or.inl (hD n F H χ ψ η₂ μ V V' hset hg)
  · have hg2 : 2 ≤ Int.gcd μ.period χ.period := by
      have : Int.gcd μ.period χ.period ≠ 0 := by
        intro h0; have := (Int.gcd_eq_zero_iff.mp h0).1; omega
      omega
    by_cases hw : (χ.ω.width : ℤ) < μ.period
    · exact Or.inr (Or.inr (Or.inr (hG n F H χ ψ η₂ μ V V' hset hg2 hw)))
    · exact Or.inr (Or.inl (lineFiner_wide h.properF hVmin hnd hg2 (by omega)))

end SkewRibbonRecognition
