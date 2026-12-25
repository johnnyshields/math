/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CorFiberFull.lean (cited tensor)
import SkewRestorationTensor.PlacedAssembly
import SkewRestorationTensor.DivisorHeadline
import SkewRestorationTensor.RestorationAssembly
import SkewGluing.FoldSupplied.Areas

/-!
# All clauses of `cor:fiber`

Formalizes `cor:fiber` clause by clause, each from the variation bound `(diagramVariesSet H p).card ≤ 2`
on the specified mates (the content of `thm:restoration`, taken here as the predicate
`VariationBound`) and the produced domino comparison:

* `fiber_inner_E_or_turn`: in every proper pitch-`p` chart of every connected Schur mate the inner is
  `E` or `E*` (no variation bound is used);
* `fiber_class_eq_of_variationBound`, `fiber_ncard_of_variationBound`: the class is the prescribed
  fiber, with its cardinality;
* `fiber_factor_areas`: the factors `B` and `E` have areas in `[2, n - 1]`;
* `fiber_prime`, `fiber_source_minimal`: the prime-pitch and source-minimal instances;
* `fiber_minimal_divisor`: passage to a minimal proper pitch `g | p`: the connected class of `F` and,
  when `g < p`, that of `E` are prescribed marked fibers over a common pitch-`g` inner.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock

/-- `thm:restoration`'s variation bound at every proper chart and pitch: exactly two or fewer
labeled residues vary on every connected Schur mate. -/
def VariationBound : Prop :=
  ∀ (χ : Chart) (q : ℕ), χ.IsProperLegal → χ.period = q →
    ∀ H, connectedClass (cellSchur χ.parent) H → (diagramVariesSet H q).card ≤ 2

/-- **`cor:fiber`, the inner of every chart of every mate.**  With no divisor `g | p`, `1 < g < p`, a
proper pitch of `E`, every proper pitch-`p` chart of every connected Schur mate has inner `E` or `E*`
up to translation. -/
theorem fiber_inner_E_or_turn {χ ψ : Chart} {H : Diagram} {p : ℕ} (hχ : χ.IsProperLegal)
    (hp : χ.period = p) (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g)
    (hH : connectedClass (cellSchur χ.parent) H) (hψ : ψ.IsProperLegal) (hψH : ψ.IsChartOf H)
    (hψp : ψ.period = p) :
    ∃ t, ψ.ω.E = translate t χ.ω.E ∨ ψ.ω.E = translate t (rotate χ.ω.E) := by
  by_contra he
  obtain ⟨t, ht⟩ := hψH
  have hS := hH.2.symm
  rw [ht, cellSchur_translate] at hS
  obtain ⟨g, hd, hg, hgp, -, -, hgE, -⟩ :=
    compare_chart_pair_of_domino domino_comparison hχ hψ hp hψp hS he
  exact free g hd hg hgp hgE

/-- **`cor:fiber`, the prescribed fiber.** -/
theorem fiber_class_eq_of_variationBound (hV : VariationBound) {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  fiber_class_eq_of_divisor_free_and_variation hχ hp free (hV χ p hχ hp)

open scoped Classical in
/-- **`cor:fiber`, the cardinality.** -/
theorem fiber_ncard_of_variationBound (hV : VariationBound) {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g) :
    (normalizedSchurClass χ.parent).ncard =
      if (∃ t, rotate χ.ω.E = translate t χ.ω.E)
      then (normalizedSchurClass χ.D).ncard else 2 * (normalizedSchurClass χ.D).ncard :=
  normalized_class_ncard_of_divisor_free_and_variation hχ hp free (hV χ p hχ hp)

/-- **`cor:fiber`, the areas of the factors.**  Every connected `B` with `s_B = s_D` and the inner
(and its half-turn) have between two and `n - 1` cells, `n` the area of the parent. -/
theorem fiber_factor_areas {χ : Chart} (hχ : χ.IsProperLegal) {B : Diagram}
    (hB : IsConnectedSkew B) (hSB : cellSchur B = cellSchur χ.D) :
    (2 ≤ B.card ∧ B.card < χ.parent.card) ∧
      (2 ≤ χ.ω.E.card ∧ χ.ω.E.card < χ.parent.card) ∧
      (2 ≤ (rotate χ.ω.E).card ∧ (rotate χ.ω.E).card < χ.parent.card) := by
  have hb : B.card = χ.D.card := card_eq_of_cellSchur_eq hχ.1 hB.1 hSB
  have hEl := hχ.inner_card_lt_of_chartOf (F := χ.parent) ⟨0, translate_zero.symm⟩
  have hDl := hχ.outer_card_lt_of_chartOf (F := χ.parent) ⟨0, translate_zero.symm⟩
  rw [hb, SkewGluing.Chart.card_rotate]
  exact ⟨⟨hχ.2.1, hDl⟩, ⟨hχ.2.2.1, hEl⟩, ⟨hχ.2.2.1, hEl⟩⟩

/-! ### Prime pitch and source-minimal charts -/

/-- At prime pitch no divisor `g`, `1 < g < p`, exists. -/
theorem free_of_prime {p : ℕ} (prime : p.Prime) (E : Diagram) :
    ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch E g := by
  intro g hd hg hgp
  rcases (Nat.dvd_prime prime).mp hd with e | e <;> omega

/-- **`cor:fiber` at prime pitch**: the prescribed fiber and its cardinality. -/
theorem fiber_prime (hV : VariationBound) {χ : Chart} {p : ℕ} (prime : p.Prime)
    (hχ : χ.IsProperLegal) (hp : χ.period = p) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  fiber_class_eq_of_variationBound hV hχ hp (free_of_prime prime _)

/-- **A source-minimal chart has a divisor-free inner**: a proper pitch `g | p`, `1 < g < p`, of the
inner gives the parent a proper chart of pitch `g` with the strictly smaller score
`(w mod g, g + w mod g) < (w, p + w)`. -/
theorem free_of_sourceMinimal {χ : Chart} {F : Diagram} {p : ℕ} (hmin : χ.IsSourceMinimal F)
    (hp : χ.period = p) : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g := by
  intro g hd hg hgp hE
  obtain ⟨hχ, hch, hle⟩ := hmin
  have hFc : IsConnectedSkew F := isConnectedSkew_of_chart hχ hch
  obtain ⟨ξ, hξ, hξch, hξp⟩ :=
    (properPitch_parent_iff_inner hFc hχ hch hp (by omega) hgp hd).mpr hE
  have hle' := hle ξ hξ hξch
  have hχp : IsProperLegalOfPitch χ p := ⟨hχ, hp⟩
  have hξg : IsProperLegalOfPitch ξ g := ⟨hξ, hξp⟩
  obtain ⟨hNχ, hEχ, -, -, hwχ⟩ := hχp.span_data hch
  obtain ⟨hNξ, hEξ, -, -, hwξ⟩ := hξg.span_data hξch
  obtain ⟨c, hc⟩ := hd
  have hw' : ξ.ω.width ≤ χ.ω.width := by
    have key : χ.ω.width + (span χ.D * c) * g = ξ.ω.width + span ξ.D * g := by
      have := hNχ.symm.trans hNξ
      rw [hc] at this
      linarith
    have h1 : (ξ.ω.width + span ξ.D * g) % g = ξ.ω.width := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwξ]
    have h2 : (χ.ω.width + (span χ.D * c) * g) % g = χ.ω.width % g := by
      rw [Nat.add_mul_mod_self_right]
    rw [key, h1] at h2
    rw [h2]
    exact Nat.mod_le _ _
  have hlex : χ.score ≤ ξ.score := hle'
  simp only [Chart.score, Prod.Lex.toLex_le_toLex] at hlex
  rw [hEχ, hEξ] at hlex
  omega

/-- **`cor:fiber` for a source-minimal chart**: the prescribed fiber. -/
theorem fiber_source_minimal (hV : VariationBound) {χ : Chart} {F : Diagram} {p : ℕ}
    (hmin : χ.IsSourceMinimal F) (hp : χ.period = p) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  fiber_class_eq_of_variationBound hV hmin.1 hp (free_of_sourceMinimal hmin hp)

/-! ### Passage to a minimal divisor pitch -/

/-- **`cor:fiber`, last sentence.**  A proper pitch-`p` chart `χ` of `F` has a minimal divisor pitch
`g | p`, `g > 1`, with a proper pitch-`g` chart `ψ` of `F` whose inner `E₀` has no proper divisor
pitch; the connected class of `F` is the prescribed fiber over `(E₀, ω₀)`, and when `g < p` the
connected class of the inner `E` of `χ` is the prescribed fiber over the same `(E₀, ω₀)` with an
outer `A`. -/
theorem fiber_minimal_divisor (hV : VariationBound) {χ : Chart} {p : ℕ} (hχ : χ.IsProperLegal)
    (hp : χ.period = p) :
    ∃ (g : ℕ) (ψ : Chart), g ∣ p ∧ 1 < g ∧ g ≤ p ∧ ψ.IsProperLegal ∧ ψ.IsChartOf χ.parent ∧
      ψ.period = g ∧ (∀ d, d ∣ g → 1 < d → d < g → ¬ HasProperPitch ψ.ω.E d) ∧
      {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur ψ.ω (cellSchur ψ.D) ∧
      (g < p → ∃ A : Diagram, (⟨A, ψ.ω⟩ : Chart).IsProperLegal ∧
        (⟨A, ψ.ω⟩ : Chart).IsChartOf χ.ω.E ∧
        {H | connectedClass (cellSchur χ.ω.E) H} = fiberClass cellSchur ψ.ω (cellSchur A)) := by
  obtain ⟨g, ψ, hg, hg1, hgp, hψ, hψch, hψp, -, hfree, hE⟩ :=
    exists_minimal_divisor_common_mark hχ hp
  refine ⟨g, ψ, hg, hg1, hgp, hψ, hψch, hψp, hfree, ?_, fun hlt => ?_⟩
  · have h := fiber_class_eq_of_variationBound hV hψ hψp hfree
    obtain ⟨t, ht⟩ := hψch
    have hs : cellSchur χ.parent = cellSchur ψ.parent := by rw [ht, cellSchur_translate]
    simpa only [hs] using h
  · obtain ⟨A, hA, hAch⟩ := hE hlt
    refine ⟨A, hA, hAch, ?_⟩
    have h := fiber_class_eq_of_variationBound hV hA (p := g) hψp hfree
    obtain ⟨t, ht⟩ := hAch
    have hs : cellSchur χ.ω.E = cellSchur (⟨A, ψ.ω⟩ : Chart).parent := by
      rw [ht, cellSchur_translate]
    simpa only [hs] using h

end SkewRestorationTensor
