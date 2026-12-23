-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ExitFactors.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ExitFactors.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ExitFactors.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.CornerKappa
import SkewRibbonPeriod.Empty.AreaLaw
import SkewRibbonPeriod.Reduction.OuterIndependentMin
import SkewRibbonPeriod.Reduction.RegroupFull
import SkewRibbonPeriod.Reduction.CoprimeExit
import SkewRibbonPeriod.CoreClass.FactorReversal

/-!
# The empty exit from the outer factors of `lem:empty-seams`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:empty-exit`), the two closing arguments once the outers are factored as in
`eq:empty-outer-factors`.

* `empty_exit_of_outer_factors` (`μ ≥ 2`): if `D = T ∘_∅ V_B` and `C = T' ∘_∅ V_A` with ribbons
  `T`, `T'` of `μ ≥ 2` cells and lines `V_B`, `V_A`, then `F = T ∘ X`, `H = T' ∘ Y` for
  `X = V_B ∘ E`, `Y = V_A ∘ U` by horizontal empty associativity (`regroup_compose`,
  `regroupMark_empty`); weighted peeling gives `s_X = s_Y`; the old charts of `X`, `Y` are
  source-minimal by `lem:oim`; and since `|X| = n / μ < n`, lower rooted-key invariance gives
  `p = q`.
* `empty_exit_of_native_factor` (`μ = 1`): if `C` is a line of `A` cells and `U = V_B ∘_∅ B_0`
  for a line `V_B` of `B ≥ 2` cells, then `H = (V_A ∘ V_B) ∘_∅ B_0` is a proper legal chart of
  width zero and inner span `q / B < q`, against the minimality of `χ'`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- An empty-kind mark of a proper legal chart is the horizontal empty mark on its inner. -/
theorem eq_emptyMarkH_of_markKind {χ : Chart} (hχ : χ.IsProperLegal)
    (hk : markKind χ.ω = .empty) : χ.ω = emptyMarkH χ.ω.E :=
  hχ.eq_emptyMarkH (W_eq_empty_of_markKind_empty hk)

/-- At an empty-kind mark the inner span is the period. -/
theorem span_eq_period_of_markKind {χ : Chart} (hχ : χ.IsProperLegal)
    (hk : markKind χ.ω = .empty) : (span χ.ω.E : ℤ) = χ.period := by
  have h := hχ.2.2.2.1.span_eq
  have hw : χ.ω.width = 0 := by
    rw [eq_emptyMarkH_of_markKind hχ hk]; simp [MarkedInner.width, emptyMarkH, span, contents]
  rw [hw] at h
  change (span χ.ω.E : ℤ) = χ.ω.period
  push_cast at h; omega

/-- **Horizontal empty associativity**: `(D₁ ∘_∅ V) ∘_∅ E = D₁ ∘_∅ (V ∘_∅ E)`. -/
theorem compose_emptyMarkH_assoc {E V D₁ : Diagram} (hE : IsConnectedSkew E)
    (hV : IsConnectedSkew V) (hD₁ : D₁.Nonempty) :
    (emptyMarkH E).compose ((emptyMarkH V).compose D₁) =
      (emptyMarkH ((emptyMarkH E).compose V)).compose D₁ := by
  rw [regroup_compose (by simp [emptyMarkH, AttachCase.IsMixed]) hV.2.1 hD₁,
    regroupMark_empty (emptyMarkH_isLegal hE) rfl hV]

/-- The span of `V ∘_∅ X` for a line `V` of `B` cells. -/
theorem span_compose_line {X V : Diagram} (hX : IsConnectedSkew X) (hV : IsConnectedSkew V)
    (hVl : IsLine V) : span ((emptyMarkH X).compose V) = V.card * span X := by
  have h := span_compose hV (emptyMarkH_isLegal hX)
  have hw : (emptyMarkH X).width = 0 := by
    simp [MarkedInner.width, emptyMarkH, span, contents]
  have hp : (emptyMarkH X).period = (span X : ℤ) := by
    have := (emptyMarkH_isLegal hX).1.span_eq
    change (span X : ℤ) = (emptyMarkH X).period + ((emptyMarkH X).width : ℤ) at this
    rw [hw] at this; push_cast at this; omega
  rw [hw, hp, ← card_eq_span_of_line hVl] at h
  push_cast at h
  exact_mod_cast h

/-- Lower rooted-key invariance at two source-minimal charts of Schur-equal diagrams of area
below `n` gives equal periods. -/
theorem period_eq_of_lower {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {G G₂ : Diagram} {ψ ψ₂ : Chart}
    (hG : IsConnectedSkew G) (hG₂ : IsConnectedSkew G₂) (hs : cellSchur G = cellSchur G₂)
    (hGn : G.card < n) (h1 : ψ.IsSourceMinimal G) (h2 : ψ₂.IsSourceMinimal G₂) :
    ψ.period = ψ₂.period := by
  have hcl : connectedClass (cellSchur G) G := ⟨hG, rfl⟩
  have hcl2 : connectedClass (cellSchur G) G₂ := ⟨hG₂, hs.symm⟩
  obtain ⟨-, -, hRI⟩ := c.jlower _ G hcl hGn
  exact key_period_eq (hRI G G₂ hcl hcl2 ⟨ψ, h1.1, h1.2.1⟩ ⟨ψ₂, h2.1, h2.2.1⟩ _ _ h1 h2)

/-- The inner of a chart in an original comparison is not a line. -/
theorem Comparison.inner_not_line {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') :
    (¬ IsRowDiagram χ.ω.E ∧ ¬ IsColumnDiagram χ.ω.E) ∧
      (¬ IsRowDiagram χ'.ω.E ∧ ¬ IsColumnDiagram χ'.ω.E) := by
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hclF : connectedClass (cellSchur F) F := ⟨hFc, rfl⟩
  have hclH : connectedClass (cellSchur F) H := ⟨hHc, c.schur.symm⟩
  exact ⟨⟨fun h => c.noLine _ hclF ⟨_, c.minF.1, c.minF.2.1, Or.inl h⟩,
      fun h => c.noLine _ hclF ⟨_, c.minF.1, c.minF.2.1, Or.inr h⟩⟩,
    ⟨fun h => c.noLine _ hclH ⟨_, c.minH.1, c.minH.2.1, Or.inl h⟩,
      fun h => c.noLine _ hclH ⟨_, c.minH.1, c.minH.2.1, Or.inr h⟩⟩⟩

/-- A chart whose outer is `T ∘_∅ V` presents its parent as `T ∘_∅ (V ∘_∅ E)`. -/
theorem schur_regrouped {χ : Chart} {F : Diagram} (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F)
    (hk : markKind χ.ω = .empty) {T V : Diagram} {t : ℤ × ℤ} (hT : IsConnectedSkew T)
    (hV : IsConnectedSkew V) (hD : χ.D = translate t ((emptyMarkH V).compose T)) :
    cellSchur F = cellSchur ((emptyMarkH ((emptyMarkH χ.ω.E).compose V)).compose T) := by
  have hω := eq_emptyMarkH_of_markKind hχ hk
  have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
  have hne : ((emptyMarkH V).compose T).Nonempty :=
    ((emptyMarkH_isLegal hV).isConnectedSkew_compose hT).2.1
  rw [chart_schur_of_isChartOf hF, hD, compose_translate_outer t hne, cellSchur_translate, hω,
    compose_emptyMarkH_assoc hE hV hT.2.1]
  rfl

/-- **`prop:empty-exit`, case `μ ≥ 2`**, from the outer factors of `eq:empty-outer-factors`. -/
theorem empty_exit_of_outer_factors {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (h1 : markKind χ.ω = .empty) (h2 : markKind χ'.ω = .empty)
    {T T' V V' : Diagram} {A B : ℕ} {tD tC : ℤ × ℤ}
    (hT : GaugeExample.IsRibbon T) (hT' : GaugeExample.IsRibbon T') (hm : 2 ≤ T.card)
    (hcard : T'.card = T.card) (hV : IsConnectedSkew V) (hV' : IsConnectedSkew V')
    (hVl : IsLine V) (hV'l : IsLine V') (hVB : V.card = B) (hV'A : V'.card = A)
    (hB : 2 ≤ B) (hA : 2 ≤ A) (hper : B * c.p = A * c.q)
    (hD : χ.D = translate tD ((emptyMarkH V).compose T))
    (hC : χ'.D = translate tC ((emptyMarkH V').compose T')) : False := by
  have hχ := c.minF
  have hχ' := c.minH
  set E := χ.ω.E with hEdef
  set U := χ'.ω.E with hUdef
  have hE : IsConnectedSkew E := hχ.1.2.2.2.1.1
  have hU : IsConnectedSkew U := hχ'.1.2.2.2.1.1
  have hω := eq_emptyMarkH_of_markKind hχ.1 h1
  have hω' := eq_emptyMarkH_of_markKind hχ'.1 h2
  set X := (emptyMarkH E).compose V with hX
  set Y := (emptyMarkH U).compose V' with hY
  have hXc : IsConnectedSkew X := (emptyMarkH_isLegal hE).isConnectedSkew_compose hV
  have hYc : IsConnectedSkew Y := (emptyMarkH_isLegal hU).isConnectedSkew_compose hV'
  have hsF := schur_regrouped hχ.1 hχ.2.1 h1 hT.1 hV hD
  have hsH := schur_regrouped hχ'.1 hχ'.2.1 h2 hT'.1 hV' hC
  have hp : (c.p : ℤ) = span E := by
    rw [hEdef, span_eq_period_of_markKind hχ.1 h1]
    exact Int.toNat_of_nonneg hχ.1.2.2.2.period_pos.le
  have hq : (c.q : ℤ) = span U := by
    rw [hUdef, span_eq_period_of_markKind hχ'.1 h2]
    exact Int.toNat_of_nonneg hχ'.1.2.2.2.period_pos.le
  have hspan : span Y = span X := by
    rw [hX, hY, span_compose_line hE hV hVl, span_compose_line hU hV' hV'l, hVB, hV'A]
    have : (B : ℤ) * span E = A * span U := by rw [← hp, ← hq]; exact_mod_cast hper
    exact_mod_cast this.symm
  have hpos : 0 < span X := Finset.card_pos.mpr (hXc.2.1.image _)
  have hsXY : cellSchur X = cellSchur Y :=
    exit_mu_ge_two_derived hXc hYc hT hT' hm hcard hspan ⟨span X, hpos⟩ rfl
      (hsF.symm.trans (c.schur.trans hsH))
  -- `lem:oim` at the old charts of `X` and `Y`
  obtain ⟨⟨hr, hc⟩, ⟨hr', hc'⟩⟩ := c.inner_not_line
  have hmin1 := outerIndependentMinimality χ F hχ hr hc V hV (by omega)
  have hmin2 := outerIndependentMinimality χ' H hχ' hr' hc' V' hV' (by omega)
  rw [hω] at hmin1
  rw [hω'] at hmin2
  -- `|X| < n`
  have hXn : X.card < n := by
    have hFc : F.card = T.card * X.card := by
      obtain ⟨s, hs⟩ := hχ.2.1
      have hne : ((emptyMarkH V).compose T).Nonempty :=
        ((emptyMarkH_isLegal hV).isConnectedSkew_compose hT.1).2.1
      rw [hs, translate_card', Chart.parent, hD, compose_translate_outer tD hne,
        translate_card', hω, compose_emptyMarkH_assoc hE hV hT.1.2.1]
      exact card_compose_empty_ribbon hXc ⟨rfl, rfl, rfl⟩ hT
    have hX1 : 1 ≤ X.card := Finset.card_pos.mpr hXc.2.1
    rw [← c.area, hFc]
    nlinarith
  have hper' := period_eq_of_lower c hXc hYc hsXY hXn hmin1 hmin2
  change (emptyMarkH E).period = (emptyMarkH U).period at hper'
  have h3 : χ.ω.period = χ'.ω.period := by rw [hω, hω']; exact hper'
  have h4 := c.larger
  change χ'.ω.period < χ.ω.period at h4
  omega

/-- The horizontal empty mark on one cell composes as a translation. -/
theorem compose_emptyMarkH_singleton (b : ℤ × ℤ) {V : Diagram} (hV : V.Nonempty) :
    (emptyMarkH {b}).compose V = SkewGluing.translate b V := by
  have hmm : minContent ({b} : Diagram) = maxContent ({b} : Diagram) := by
    simp [minContent, maxContent, contents]
  have hvH : vH ({b} : Diagram) = (0, 1) := by
    simp only [vH, ne, sw, hmm]
    ext <;> simp
  have horig : ∀ d : ℤ × ℤ, (emptyMarkH ({b} : Diagram)).origin V d = d := by
    intro d
    change content d • vH ({b} : Diagram) + d.1 • eCell = d
    rw [hvH]
    ext <;> simp [content, eCell]
  have hupE : (emptyMarkH ({b} : Diagram)).upper = ∅ := by
    simp [MarkedInner.upper, emptyMarkH, SkewGluing.translate]
  ext x
  rw [mem_compose hV, mem_translate]
  simp only [hupE, horig]
  constructor
  · rintro (⟨d, hd, hx⟩ | ⟨d, -, -, hx⟩)
    · rw [mem_translate] at hx
      change x - d ∈ ({b} : Diagram) at hx
      rw [Finset.mem_singleton] at hx
      have : x - b = d := by rw [← hx]; abel
      rwa [this]
    · simp [SkewGluing.translate] at hx
  · intro hx
    refine Or.inl ⟨x - b, hx, ?_⟩
    rw [mem_translate]
    change x - (x - b) ∈ ({b} : Diagram)
    simp

/-- **`prop:empty-exit`, case `μ = 1`, the closing step.**  If the competing outer `C` is a line of
`A ≥ 2` cells and its native is `U = V_B ∘_∅ B_0` for a line `V_B` of `B ≥ 2` cells, then `H`
carries the empty chart `(V_A ∘_∅ V_B) ∘_∅ B_0` of inner span `q / B`, against the minimality of
`χ'`. -/
theorem empty_exit_of_native_factor {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (h2 : markKind χ'.ω = .empty)
    {B₀ V'' : Diagram} {B : ℕ} {u : ℤ × ℤ} (hB₀ : IsConnectedSkew B₀)
    (hV'' : IsConnectedSkew V'') (hV''l : IsLine V'') (hV''B : V''.card = B) (hB : 2 ≤ B)
    (hU : χ'.ω.E = translate u ((emptyMarkH B₀).compose V'')) : False := by
  have hχ' := c.minH
  have hω' := eq_emptyMarkH_of_markKind hχ'.1 h2
  set U := χ'.ω.E with hUdef
  have hUc : IsConnectedSkew U := hχ'.1.2.2.2.1.1
  have hCc : IsConnectedSkew χ'.D := hχ'.1.1
  -- `B₀` has at least two cells, since `U` is not a line
  obtain ⟨-, ⟨hr', hc'⟩⟩ := c.inner_not_line
  have hB₀2 : 2 ≤ B₀.card := by
    by_contra hlt
    obtain ⟨b, hb⟩ : ∃ b, B₀ = {b} := by
      have h1 : 0 < B₀.card := Finset.card_pos.mpr hB₀.2.1
      exact Finset.card_eq_one.mp (by omega)
    rw [hb, compose_emptyMarkH_singleton b hV''.2.1, SkewGluing.translate_translate] at hU
    rcases hV''l with ⟨r, hr⟩ | ⟨k, hk⟩
    · exact hr' ⟨r + (u + b).1, fun x hx => by
        rw [← hUdef, hU, mem_translate] at hx
        have := hr _ hx
        simp only [Prod.fst_sub, Prod.fst_add] at this ⊢; omega⟩
    · exact hc' ⟨k + (u + b).2, fun x hx => by
        rw [← hUdef, hU, mem_translate] at hx
        have := hk _ hx
        simp only [Prod.snd_sub, Prod.snd_add] at this ⊢; omega⟩
  -- the new chart
  set K := (emptyMarkH V'').compose χ'.D with hK
  have hKc : IsConnectedSkew K := (emptyMarkH_isLegal hV'').isConnectedSkew_compose hCc
  have hK2 : 2 ≤ K.card :=
    le_trans hχ'.1.2.1 (card_le_card_compose (emptyMarkH_isLegal hV'') hCc.2.1)
  let ψ : Chart := ⟨K, emptyMarkH B₀⟩
  have hψ : ψ.IsProperLegal := ⟨hKc, hK2, hB₀2, emptyMarkH_isLegal hB₀⟩
  have hψch : ψ.IsChartOf H := by
    obtain ⟨s, hs⟩ := hχ'.2.1
    have hne : ((emptyMarkH B₀).compose V'').Nonempty :=
      ((emptyMarkH_isLegal hB₀).isConnectedSkew_compose hV'').2.1
    refine ⟨s + u, ?_⟩
    rw [hs]
    change translate s (χ'.ω.compose χ'.D) = translate (s + u) ((emptyMarkH B₀).compose K)
    rw [hω', hU, hK, compose_emptyMarkH_assoc hB₀ hV'' hCc.2.1]
    have e : emptyMarkH (SkewGluing.translate u ((emptyMarkH B₀).compose V'')) =
        (emptyMarkH ((emptyMarkH B₀).compose V'')).translate u := by
      refine mi_ext rfl ?_ ?_ rfl
      · simp [emptyMarkH, MarkedInner.translate, SkewGluing.translate]
      · change vH _ = vH _
        simp only [vH, ne_translate hne, sw_translate hne]
        abel
    rw [e, compose_translate, SkewGluing.translate_translate]
  have hle := hχ'.2.2 ψ hψ hψch
  -- scores: `(0, span U)` against `(0, span B₀)`
  have hwU : χ'.ω.width = 0 := by rw [hω']; simp [MarkedInner.width, emptyMarkH, span, contents]
  have hwB : ψ.ω.width = 0 := by simp [ψ, MarkedInner.width, emptyMarkH, span, contents]
  have hspanU : span U = B * span B₀ := by
    rw [hU, span_translate, span_compose_line hB₀ hV'' hV''l, hV''B]
  have hpos : 0 < span B₀ := Finset.card_pos.mpr (hB₀.2.1.image _)
  have hlt : span ψ.ω.E < span χ'.ω.E := by
    change span B₀ < span U
    rw [hspanU]; nlinarith
  unfold Chart.score at hle
  rw [hwU, hwB] at hle
  exact absurd hle (not_le.mpr (Prod.Lex.toLex_strictMono (Prod.mk_lt_mk_iff_right.mpr hlt)))

end SkewRibbonPeriod
