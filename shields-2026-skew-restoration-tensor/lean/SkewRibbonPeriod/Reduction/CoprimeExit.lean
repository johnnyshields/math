-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CoprimeExit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CoprimeExit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CoprimeExit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.NonlineExitCaseA
import SkewRibbonPeriod.Reduction.RibbonClassification

/-!
# `prop:coprime-exit` for ordinary marks

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `prop:coprime-exit`).

For coprime periods nothing is stripped, so the core charts have line natives in a common axis
(`CoreChartPairR2.coprime_axis`).  Read as row-line actions, a row outer makes the core of `F` a
line, hence `F` a ribbon, excluded by `RibbonPeriodAgreement`; otherwise the rows of the ribbon
outer are divisible by `q` (`terminal_ribbon_rows` with `(A, B) = (p, q)`), the outer splits as
`D₁ ∘_∅ V_q` (`decomp_of_sameFn`), and `exit_of_decomp` closes.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem parent_row_of_outer_row {ρ : Chart} {Fρ : Diagram} (hρ : ρ.IsProperLegal)
    (hF : ρ.IsChartOf Fρ) (hr : IsRowDiagram ρ.ω.E) (hD : IsRowDiagram ρ.D) :
    IsRowDiagram Fρ := by
  obtain ⟨s, u, h⟩ := exists_rowMark_of_row hρ.2.2.2 hρ.2.2.1 hr
  have hc := (h.cellProfile_compose hρ.1).1
  have hp := (h.cellProfile_compose hρ.1).2
  have h0 : (cellProfile ρ.D).1 = 0 := (profile_rows_zero_iff_row hρ.1).2 hD
  have h1 : (cellProfile (ρ.ω.compose ρ.D)).1 = 0 := by rw [hp]; exact h0
  have hrow := (profile_rows_zero_iff_row hc).1 h1
  obtain ⟨t, ht⟩ := hF
  obtain ⟨r, hr'⟩ := hrow
  refine ⟨r + t.1, fun x hx => ?_⟩
  rw [ht] at hx
  have := hr' _ (mem_translate.mp hx)
  simp only [Prod.fst_sub] at this
  omega

/-- A comparison of coprime periods with a distinct source mark is excluded. -/
theorem coprime_exit_distinct {n : ℕ} {R' : Diagram → Diagram → Prop} {F H : Diagram}
    {χ χ' : Chart} (hAR : AlignedReconstruction) (hOIM : OuterIndependentMinimality)
    (hR : RibbonPeriodAgreement) (c : Comparison n F H χ χ')
    (d : CoreChartPairR2 SameFnUpToAT R' F H χ χ') (hRI : RegroupAt χ.ω)
    (hcop : Nat.Coprime c.p c.q) : False := by
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hq2 : 2 ≤ c.q := by
    have := c.minH.1.2.2.2.period_pos
    have := period_ge_two c.minH.1
    unfold Comparison.q; omega
  have hlt := c.q_lt_p
  obtain ⟨ψ, ψ', hp, hp', hψF, hψ'H, hper, hper', -, -, ho, -, -, -, hax⟩ :=
    d.coprime_axis c.minF.1 c.minH.1 c.joint c.area hFc hHc hcop hq2 hlt
  have hψD : IsConnectedSkew ψ.D := hp.1
  -- read the cores as row-line actions
  obtain ⟨ρ, ρ', Fρ, Hρ, hρ, hρ', hρF, hρ'H, hρper, hρper', hρrow, hρrow', hρD, hρD', hsρ, hFρ⟩ :
      ∃ (ρ ρ' : Chart) (Fρ Hρ : Diagram), ρ.IsProperLegal ∧ ρ'.IsProperLegal ∧ ρ.IsChartOf Fρ ∧
        ρ'.IsChartOf Hρ ∧ ρ.period = ψ.period ∧ ρ'.period = ψ'.period ∧
        IsRowDiagram ρ.ω.E ∧ IsRowDiagram ρ'.ω.E ∧ SameFnUpToAT ψ.D ρ.D ∧
        SameFnUpToAT ψ'.D ρ'.D ∧ cellSchur Fρ = cellSchur Hρ ∧
        (IsLine Fρ → IsLine (coreDiagram F)) := by
    rcases hax with ⟨hr, hr'⟩ | ⟨hcol, hcol'⟩
    · exact ⟨ψ, ψ', _, _, hp, hp', hψF, hψ'H, rfl, rfl, hr, hr', SameFnUpToAT.refl _,
        SameFnUpToAT.refl _, d.schur, id⟩
    · obtain ⟨ρ, hρ, hρP, hρper, hρrow, hρD⟩ := column_to_row hp hcol
      obtain ⟨ρ', hρ', hρP', hρper', hρrow', hρD'⟩ := column_to_row hp' hcol'
      refine ⟨ρ, ρ', antitranspose (coreDiagram F), antitranspose (coreDiagram H), hρ, hρ', ?_, ?_,
        hρper, hρper', hρrow, hρrow', hρD.toFn, hρD'.toFn, ?_, ?_⟩
      · obtain ⟨t0, ht0⟩ := hψF
        exact ⟨atVec t0, by rw [ht0, antitranspose_translate, ← hρP]⟩
      · obtain ⟨t0, ht0⟩ := hψ'H
        exact ⟨atVec t0, by rw [ht0, antitranspose_translate, ← hρP']⟩
      · rw [cellSchur_antitranspose, cellSchur_antitranspose, d.schur]
      · intro hl
        have := isLine_antitranspose hl
        rwa [show antitranspose (antitranspose (coreDiagram F)) = coreDiagram F from
          antitranspose_antitranspose] at this
  have hfn : SameFnUpToAT χ.D ρ.D := ho.trans hρD
  by_cases hrow : IsRowDiagram ρ.D
  · have hrowF := parent_row_of_outer_row hρ hρF hρrow hrow
    have hl : IsLine (coreDiagram F) := hFρ (Or.inl hrowF)
    exact comparison_false_of_ribbon hR c (interior_empty_of_core_line hFc hl)
  · have hρDc : IsConnectedSkew ρ.D := hρ.1
    have hribρ : interior ρ.D = ∅ :=
      ribbon_of_sameFn c.minF.1.1 hρDc c.ribbon hfn
    have hpq : ρ.period.toNat * c.q = ρ'.period.toNat * c.p := by
      have e1 : ρ.period.toNat = c.p := by rw [hρper, hper]; rfl
      have e2 : ρ'.period.toNat = c.q := by rw [hρper', hper']; rfl
      rw [e1, e2]; ring
    obtain ⟨m, Pt, hPt0, hm1, hdiv⟩ := terminal_ribbon_rows hρ hρ' hρF hρ'H hsρ hρrow hρrow'
      hribρ hrow hcop hpq
    have hdec := decomp_of_sameFn c.minF.1.1 c.ribbon hρDc hfn
      (by omega : 2 ≤ c.q) hPt0 hm1 hdiv
    have hperZ : (c.q : ℤ) * χ.period = c.p * χ'.period := by
      have e1 : (c.p : ℤ) = χ.period := Int.toNat_of_nonneg c.minF.1.2.2.2.period_pos.le
      have e2 : (c.q : ℤ) = χ'.period := Int.toNat_of_nonneg c.minH.1.2.2.2.period_pos.le
      rw [← e1, ← e2]; ring
    exact exit_of_decomp hAR hOIM c hRI (by omega : 2 ≤ c.q) (by omega : 2 ≤ c.p) hperZ hdec

theorem W_eq_empty_of_markKind_empty {ω : MarkedInner} (hk : markKind ω = .empty) : ω.W = ∅ := by
  unfold markKind at hk
  by_cases h : ω.width = 0
  · by_contra hW
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hW
    have : (contents ω.W).Nonempty := ⟨content x, content_mem_contents hx⟩
    have h1 : 0 < span ω.W := Finset.card_pos.mpr this
    have h2 : ω.width = span ω.W := rfl
    omega
  · rw [if_neg h] at hk
    by_cases h' : phaseS ω = phaseT ω <;> simp [h'] at hk

theorem markKind_cases (ω : MarkedInner) :
    markKind ω = .empty ∨ markKind ω = .coincident ∨ markKind ω = .distinct := by
  cases h : markKind ω <;> simp

/-- **`prop:coprime-exit`, ordinary marks.** The original comparison cannot have coprime periods. -/
theorem coprime_exit_ord {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hAR : AlignedReconstruction)
    (hOIM : OuterIndependentMinimality) (hRegOrd : RegroupOrd) (hR : RibbonPeriodAgreement)
    (c : Comparison n F H χ χ') (hord : ¬ χ.ω.case.IsMixed) (hord' : ¬ χ'.ω.case.IsMixed)
    (hcop : Nat.Coprime c.p c.q) : False := by
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hq2 : 2 ≤ c.q := by
    have := c.minH.1.2.2.2.period_pos
    have := period_ge_two c.minH.1
    unfold Comparison.q; omega
  have hpair := coreChartPair_of_ordinary c.minF.1 c.minH.1 c.minF.2.1 c.minH.2.1 hord hord'
    c.schur
  obtain ⟨hEr, -⟩ := coprime_natives_ribbon c.minF.1 c.minH.1 c.joint c.area hFc hHc hpair hcop
    hq2 c.q_lt_p
  rcases markKind_cases χ.ω with hk | hk | hk
  · exact comparison_false_empty_mark hR c hEr ⟨c.minF.1.2.2.2, W_eq_empty_of_markKind_empty hk⟩
  · have hW : χ.ω.W.Nonempty := by
      by_contra h
      have hW : χ.ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have : χ.ω.width = 0 := by simp [MarkedInner.width, span, contents, hW]
      unfold markKind at hk
      rw [if_pos this] at hk
      cases hk
    exact markKind_ne_coincident_of_ribbon ⟨c.minF.1.2.2.2, hW⟩ hord hEr hk
  · by_cases hk' : markKind χ'.ω = .distinct
    · exact coprime_exit_distinct hAR hOIM hR c
        (coreChartPair_distinct_ord c.minF.1 c.minH.1 c.minF.2.1 c.minH.2.1 hord hord' hk hk'
          c.schur) (regroupAt_of_ord hRegOrd c.minF.1.2.2.2 (markKind_distinct_W hk) hord) hcop
    · exact coprime_exit_distinct hAR hOIM hR c
        (coreChartPair_distinct_collapse_ord c.minF.1 c.minH.1 c.minF.2.1 c.minH.2.1 hord hord'
          hk hk' c.schur) (regroupAt_of_ord hRegOrd c.minF.1.2.2.2 (markKind_distinct_W hk) hord)
        hcop

end SkewRibbonPeriod
