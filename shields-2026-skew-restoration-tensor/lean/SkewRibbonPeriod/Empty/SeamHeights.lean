-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamHeights.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.FreshDescent.Chain
import SkewRibbonPeriod.Reduction.ZeroOffsetDescent
import SkewRibbonPeriod.Reduction.CoreChartAll
import SkewRibbonPeriod.Core.CoreFull
import SkewRibbonPeriod.Reduction.LineEntryI
import SkewRibbonPeriod.Empty.ExitFactors

/-!
# The `g`-bodies of the two empty natives

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `lem:empty-seams`): "In this empty setting every fresh minimum has width
zero ... Reattaching the actual empty factors on each side gives `E_0 = Row_A ∘ V_E`,
`U_0 = Row_B ∘ V_U`, `N_{V_E} = N_{V_U} = g`."

What the seam argument consumes from this is the height pattern `𝒫(g, 0)` of both natives: every
diagonal `j g` and `(j + 1) g - 1` is a single cell.  Along the descent chain of the two whole
cores (`fresh_descent_chain`), a native of width zero is a zero-offset chain of empty factors over
a line (`native_chain`), whose index divides both displayed periods; height propagation
(`hasPHeights_of_chain`) and grouping give `𝒫(g, 0)` for the core, and the core has the heights
of the native (`emptyNatives_hasPHeights`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **The native chain.**  Along a descent chain whose displayed chart on the first parent has
width zero, its native is a zero-offset chain over a line, of index dividing both periods. -/
theorem native_chain {F H : Diagram} {χ χ' : Chart} {g : ℕ} (h : DescentChain F H χ χ' g)
    (hχ : χ.IsProperLegal) (h0 : χ.ω.width = 0) :
    ∃ D₀ : ℕ, (D₀ : ℤ) ∣ χ.period ∧ (D₀ : ℤ) ∣ χ'.period ∧ ZeroOffsetChain χ.ω.E D₀ 0 := by
  have base : ∀ {ρ : Chart}, ρ.IsProperLegal → IsLine ρ.ω.E → ZeroOffsetChain ρ.ω.E 1 0 := by
    intro ρ hρ hl
    have hE : IsConnectedSkew ρ.ω.E := hρ.2.2.2.1.1
    exact .ribbon hE ((interior_eq_empty_iff_card_eq_span hE.1).2 (card_eq_span_of_line hl))
  induction h with
  | terminal _ _ _ _ _ hax =>
    refine ⟨1, by simp, by simp, base hχ ?_⟩
    rcases hax with ⟨a, -⟩ | ⟨a, -⟩
    · exact Or.inl a
    · exact Or.inr a
  | @step F H χ χ' χ₁ χ₁' κ κ' d g hs _ ih =>
    obtain ⟨h10, hκ0⟩ := hs.width_zero h0
    obtain ⟨D₁, d1, d1', hch⟩ := ih hs.proper h10
    obtain ⟨t, hnat⟩ := hs.native
    have hκ2 : 2 ≤ κ.period := by rw [hs.period_eq]; exact_mod_cast hs.two_le
    have hz : ZeroOffsetOrd κ := Or.inl (W_eq_empty_of_width_zero hκ0)
    have hst := ZeroOffsetChain.step κ t hch hs.legal hκ2 hz
    rw [← hnat, hκ0, mul_zero, add_zero] at hst
    refine ⟨κ.period.toNat * D₁, ?_, ?_, hst⟩
    · rw [← hs.per]; push_cast
      rw [Int.toNat_of_nonneg (by omega), mul_comm]
      exact mul_dvd_mul_right d1 _
    · rw [← hs.per']; push_cast
      rw [Int.toNat_of_nonneg (by omega), mul_comm]
      exact mul_dvd_mul_right d1' _
  | transport ht _ _ => exact ⟨1, by simp, by simp, base hχ ht.1⟩
  | @transport' F H χ χ' χ₂ g ht _ ih =>
    obtain ⟨D₀, d1, d2, hch⟩ := ih hχ h0
    have : χ₂.period = χ'.period := by change χ₂.ω.period = χ'.ω.period; rw [ht.2.2.1]
    exact ⟨D₀, d1, this ▸ d2, hch⟩

theorem HasPHeights.untranslate {S : Diagram} {D v : ℕ} (t : ℤ × ℤ)
    (h : HasPHeights (SkewGluing.translate t S) D v) : HasPHeights S D v := by
  have := h.translate_of (-t)
  rwa [SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero] at this

/-- `𝒫(D₀, 0)` for a native whose core is a translate of a zero-offset chain, grouped to any
multiple `g` of `D₀` dividing the span. -/
theorem hasPHeights_native {E : Diagram} (hE : IsConnectedSkew E) {u : ℤ × ℤ} {D₀ g : ℕ}
    (hch : ZeroOffsetChain (SkewGluing.translate u (coreDiagram E)) D₀ 0) (hdvd : D₀ ∣ g)
    (hg : 0 < g) (hspan : g ∣ span E) : HasPHeights E g 0 := by
  have h1 := HasPHeights.untranslate u (hasPHeights_of_chain hch)
  have h2 := hasPHeights_of_core hE h1
  obtain ⟨e, rfl⟩ := hdvd
  have he : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hg)
  rw [mul_comm]
  exact h2.group he (Nat.mod_eq_zero_of_dvd (by rw [mul_comm]; exact hspan))

theorem not_mixed_of_empty {χ : Chart} (hχ : χ.IsProperLegal) (hk : markKind χ.ω = .empty) :
    ¬ χ.ω.case.IsMixed :=
  not_mixed_of_ne_distinct hχ (by rw [hk]; decide)

/-- **`𝒫(g, 0)` for both empty natives.**  For a comparison with two empty marks and periods
`p = A g`, `q = B g`, `gcd (A, B) = 1`, both natives have `𝒫(g, 0)`. -/
theorem emptyNatives_hasPHeights {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (hnd : ¬ c.q ∣ c.p) (h1 : markKind χ.ω = .empty)
    (h2 : markKind χ'.ω = .empty) {A B g : ℕ} (hg : 0 < g) (hpA : c.p = A * g)
    (hqB : c.q = B * g) (hAB : Nat.Coprime A B) :
    HasPHeights χ.ω.E g 0 ∧ HasPHeights χ'.ω.E g 0 := by
  obtain ⟨hnd1, hnd2⟩ := c.not_dvd_int hnd
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc := connected_of_isChartOf c.minH.1 c.minH.2.1
  obtain ⟨ψ, hp, hψF, hper, hw, -, u, hu⟩ := core_chart_of_ordinary c.minF.1
    (not_mixed_of_empty c.minF.1 h1)
  obtain ⟨ψ', hp', hψ'H, hper', hw', -, u', hu'⟩ := core_chart_of_ordinary c.minH.1
    (not_mixed_of_empty c.minH.1 h2)
  obtain ⟨sF, hsF⟩ := c.minF.2.1
  obtain ⟨sH, hsH⟩ := c.minH.2.1
  have e1 : coreDiagram F = coreDiagram χ.parent := by
    rw [hsF]; exact coreDiagram_translate (connected_of_chart_parent c.minF.1) sF
  have e2 : coreDiagram H = coreDiagram χ'.parent := by
    rw [hsH]; exact coreDiagram_translate (connected_of_chart_parent c.minH.1) sH
  rw [← e1] at hψF
  rw [← e2] at hψ'H
  have hcard : (coreDiagram F).card = n := by rw [card_coreDiagram hFc]; exact c.area
  have hFF : FullFiberClass (coreDiagram F) := by
    rcases core_full (by rw [hcard]; exact c.joint) (zeroFreeDiagram_coreDiagram hFc) with
      ⟨hno, -⟩ | ⟨-, h⟩
    · exact absurd ⟨ψ, hp, hψF⟩ hno
    · exact h
  obtain ⟨g', hch, -⟩ := fresh_descent_chain n c.joint _ _ ψ ψ' hp hψF hp' hψ'H
    (cellSchur_coreDiagram_eq hFc hHc c.schur) hcard hFF (by rw [hper, hper']; exact hnd1)
    (by rw [hper, hper']; exact hnd2)
  have hw0 : χ.ω.width = 0 := by
    have := W_eq_empty_of_markKind_empty h1; exact width_eq_zero_of_eq_empty this
  have hw0' : χ'.ω.width = 0 := by
    have := W_eq_empty_of_markKind_empty h2; exact width_eq_zero_of_eq_empty this
  have hp0 : 0 < χ.period := c.minF.1.2.2.2.period_pos
  have hq0 : 0 < χ'.period := c.minH.1.2.2.2.period_pos
  have ep : χ.period = ((A * g : ℕ) : ℤ) := by
    rw [← hpA]; unfold Comparison.p; rw [Int.toNat_of_nonneg hp0.le]
  have eq : χ'.period = ((B * g : ℕ) : ℤ) := by
    rw [← hqB]; unfold Comparison.q; rw [Int.toNat_of_nonneg hq0.le]
  have key : ∀ D₀ : ℕ, (D₀ : ℤ) ∣ χ.period → (D₀ : ℤ) ∣ χ'.period → D₀ ∣ g := by
    intro D₀ d1 d2
    rw [ep] at d1
    rw [eq] at d2
    have a : D₀ ∣ A * g := by exact_mod_cast d1
    have b : D₀ ∣ B * g := by exact_mod_cast d2
    have := Nat.dvd_gcd a b
    rwa [Nat.gcd_mul_right, hAB, one_mul] at this
  have hspE : g ∣ span χ.ω.E := by
    have := span_eq_period_of_markKind c.minF.1 h1
    have : (span χ.ω.E : ℤ) = ((A * g : ℕ) : ℤ) := by rw [← ep, this]
    exact ⟨A, by rw [mul_comm]; exact_mod_cast this⟩
  have hspU : g ∣ span χ'.ω.E := by
    have := span_eq_period_of_markKind c.minH.1 h2
    have : (span χ'.ω.E : ℤ) = ((B * g : ℕ) : ℤ) := by rw [← eq, this]
    exact ⟨B, by rw [mul_comm]; exact_mod_cast this⟩
  constructor
  · obtain ⟨D₀, d1, d2, hc⟩ := native_chain hch hp (by rw [hw]; exact hw0)
    rw [hper, hper'] at *
    rw [hu] at hc
    exact hasPHeights_native c.minF.1.2.2.2.1.1 hc (key D₀ d1 d2) hg hspE
  · obtain ⟨D₀, d1, d2, hc⟩ := native_chain hch.symm hp' (by rw [hw']; exact hw0')
    rw [hper, hper'] at *
    rw [hu'] at hc
    exact hasPHeights_native c.minH.1.2.2.2.1.1 hc (key D₀ d2 d1) hg hspU

end SkewRibbonPeriod
