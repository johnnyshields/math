-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/AmplifiedExitCur.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/AmplifiedExitCur.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/AmplifiedExitCur.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.TwoCopyComparison
import SkewRibbonRecognition.Completion.OrdinaryActive
import SkewRibbonRecognition.Completion.RecognitionCur
import SkewRibbonPeriod.OuterIndependent

/-!
# The amplified comparison, as the completion consumes it

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Amplified ordinary and EMPTY comparisons"
(`ge:ordinary-amplified`), positive finer, in the form `OrdinaryAmplified` of
`SkewRibbonRecognition.Completion.OrdinaryActive`.

* `OrdinaryTwoCopyPair` (`ph:ordinary-two-copy`, the `G`-equation): at a wholly private ordinary
  active pair `(i, j)`, the cofaces of `Z = Row₂ ∘_μ J` and of `Z*` at the proper columns `r + j`
  and `r + j + ε` are equal up to a sign.  The left coframe `C_Z` of the paper is read, as in
  `OrdinaryPair`, as the right coface of `Z*`.
* `EmptyTwoCopyPair`, `emptyAmplified_of`: the same at an empty finer, `v = s = t = ε = 0`, with
  the missing middle row `X_Z(r) = 0`.
* `ordinaryAmplified_of`: `OrdinaryAmplified` from `OrdinaryTwoCopyPair`.  Every proper root of `Z`
  has period divisible by `r` (`Chart.IsSourceMinimal.outer_period_dvd`, the outer-independent
  minimality of `Shields2026CornerDescent` at the nonline inner), `|Z| ≤ |E| < n` (a horizontal
  domino of the nonline coarse outer), and `amplified_any` gives `Z = Z*`, hence `J = J*`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`ph:ordinary-two-copy`, the `G`-equation.** -/
def OrdinaryTwoCopyPairCur : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
    BranchCtx n F H χ ψ L → CurrentEq L → (∀ σ, OrdinaryShape L s.toNat t.toNat σ) →
    L.μ.W.Nonempty → L.μ.case = .a → L.μ.IsPhases s t →
    OrdinaryPair L.μ s t L.δ jk jk' i → PrivatePair L.μ s t L.δ jk i →
    ∃ (jZ : Fin (cellProfile (twoCopy L.μ)).1)
      (jZ' : Fin (cellProfile (SkewGluing.rotate (twoCopy L.μ))).1) (σ : ℚ), (σ = 1 ∨ σ = -1) ∧
      cofaceG (cellProfile (SkewGluing.rotate (twoCopy L.μ))).2 jZ' =
        (σ : FractionRing Lambda) * cofaceG (cellProfile (twoCopy L.μ)).2 jZ ∧
      properCols (cellProfile (twoCopy L.μ)).2 jZ =
        L.μ.period + properCols (cellProfile L.μ.E).2 jk ∧
      properCols (cellProfile (SkewGluing.rotate (twoCopy L.μ))).2 jZ' =
        L.μ.period + properCols (cellProfile L.μ.E).2 jk + ((L.μ.width : ℤ) - s - t)


/-- **`ge:ordinary-amplified`** at a landing with the current equality and the finite-block shape. -/
def OrdinaryAmplifiedCur : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ)
    (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) (hph : L.μ.IsPhases s t),
    BranchCtx n F H χ ψ L → CurrentEq L → (∀ σ, OrdinaryShape L s.toNat t.toNat σ) →
    type_of% (ordinary_twoCopy_coframes L.legal hW hca hph) →
    OrdinaryPair L.μ s t L.δ jk jk' i → PrivatePair L.μ s t L.δ jk i →
    Reflection L ∨ ImprovingChart L

/-- **`ge:ordinary-amplified`**, empty finer, with the current equality and the shape. -/
def EmptyAmplifiedCur : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
    BranchCtx n F H χ ψ L → CurrentEq L → (∀ σ, OrdinaryShape L 0 0 σ) → L.μ.W = ∅ →
    properCols (cellProfile L.μ.rotate.E).2 jk' = properCols (cellProfile L.μ.E).2 jk →
    (∀ x, (cellProfile L.μ.E).2.xi x ≠ i) → (∀ x, (cellProfile L.μ.rotate.E).2.xi x ≠ i) →
    (∃ σ : ℚ, (σ = 1 ∨ σ = -1) ∧
      cofaceG (cellProfile L.μ.rotate.E).2 jk' =
        (σ : FractionRing Lambda) * cofaceG (cellProfile L.μ.E).2 jk ∧
      cofaceP (cellProfile L.μ.rotate.E).2 i =
        (σ : FractionRing Lambda) * cofaceP (cellProfile L.μ.E).2 i) →
    0 < i → 0 < properCols (cellProfile L.μ.E).2 jk →
    i < L.μ.period → properCols (cellProfile L.μ.E).2 jk < L.μ.period →
    i + properCols (cellProfile L.μ.E).2 jk = L.μ.period - L.w →
    Reflection L ∨ ImprovingChart L

/-- The coarse outer of a landing is not a line: equal functions with a line force a translate. -/
theorem landing_outer_not_column_cur (L : LandingData) : ¬ IsColumnDiagram L.V := by
  intro hcol
  obtain ⟨w, hw⟩ := eq_translate_of_cellSchur_eq_of_isLine L.connV (Or.inr hcol) L.connV'.1
    L.schur_eq.symm
  exact L.ne w hw

/-- **`OrdinaryAmplified`** from `ph:ordinary-two-copy`. -/
theorem ordinaryAmplifiedCur_of (hT : OrdinaryTwoCopyPairCur) : OrdinaryAmplifiedCur := by
  intro n F H χ ψ L s t jk jk' i hW hca hph hc hcurE hsh _ hpair hpriv
  obtain ⟨jZ, jZ', σ, -, heq, hjZ, hjZ'⟩ :=
    hT n F H χ ψ L s t jk jk' i hc hcurE hsh hW hca hph hpair hpriv
  obtain ⟨-, -, -, -, -, -, -, hiε, hjε, hvi, hvj, hw⟩ := hpair
  obtain ⟨-, ⟨hiδ1, hiδ2⟩, -⟩ := hpriv
  have hμ := L.legal
  have hl : L.μ.IsLegalNonempty := ⟨hμ, hW⟩
  have hw' := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hvr := hw'.v_lt; have hs2 := hw'.s_le; have ht := hw'.t_lt; have hs1 := hw'.s_pos
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := hμ.period_toNat_cast
  have hs0 := hph.1; have ht0 := hph.2.2.1
  have hsN : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htN : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg (by omega)
  obtain ⟨hN, two, hXp⟩ := twoCopy_comparison hμ hW hca hph (r := L.μ.period.toNat)
    (v := L.μ.width) rfl rfl
  have hZ := isConnectedSkew_twoCopy hμ (μ := L.μ)
  -- every proper root of `Z` has period divisible by `r`
  have hroot : ∀ χ' : Chart, χ'.IsProperLegal → χ'.IsChartOf (twoCopy L.μ) →
      ((L.μ.period.toNat : ℕ) : ℤ) ∣ χ'.period := by
    intro χ' h1 h2
    rw [hrz]
    exact (show (Chart.mk L.V L.μ).IsSourceMinimal (Chart.mk L.V L.μ).parent from L.minimal)
      |>.outer_period_dvd hc.2.2.2.1 row2_connected (by decide) h1 h2
  -- `|Z| ≤ |E| < n`
  have hZn : (twoCopy L.μ).card ≤ n := by
    have hdom : ∃ d ∈ L.V, d + (0, 1) ∈ L.V := by
      by_contra hno
      push Not at hno
      exact landing_outer_not_column_cur L (column_of_no_domino L.connV hno)
    obtain ⟨d, hd, hd'⟩ := hdom
    have := card_twoCopy_le (μ := L.μ) hca L.connV.2.1 hd hd'
    have hE : L.E.card < n := hc.2.2.2.2.2
    change (twoCopy L.μ).card ≤ n
    exact this.trans (le_of_lt hE)
  obtain ⟨w, hw⟩ := amplified_any hZ hN hvr (p := L.μ.period.toNat + s.toNat) (q := t.toNat)
    (by omega) (by omega) (by omega) two hXp hroot jZ jZ' heq
    (by rw [hjZ]; push_cast; omega) (by rw [hjZ']; push_cast; omega)
    (by rw [hjZ, hjZ']; push_cast; rw [hrz, hsN, htN]; ring)
    (by rw [hN, hjZ]; push_cast; omega)
    (by
      rw [hN, hjZ']; push_cast
      have : L.δ = (L.μ.width : ℤ) - L.w := rfl
      omega)
    hc.1.joint hZn
  obtain ⟨w', hw'⟩ := rotate_of_twoCopy hμ hW hca hph hw
  exact Or.inl (rotate_equivTranslate_of_diagram hμ (Or.inl hca) hw')

/-- **`ph:ordinary-two-copy`, the `G`-equation, empty finer** (`v = s = t = ε = 0`). -/
def EmptyTwoCopyPairCur : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
    BranchCtx n F H χ ψ L → CurrentEq L → (∀ σ, OrdinaryShape L 0 0 σ) → L.μ.W = ∅ →
    properCols (cellProfile L.μ.rotate.E).2 jk' = properCols (cellProfile L.μ.E).2 jk →
    (∀ x, (cellProfile L.μ.E).2.xi x ≠ i) → (∀ x, (cellProfile L.μ.rotate.E).2.xi x ≠ i) →
    (∃ σ : ℚ, (σ = 1 ∨ σ = -1) ∧
      cofaceG (cellProfile L.μ.rotate.E).2 jk' =
        (σ : FractionRing Lambda) * cofaceG (cellProfile L.μ.E).2 jk ∧
      cofaceP (cellProfile L.μ.rotate.E).2 i =
        (σ : FractionRing Lambda) * cofaceP (cellProfile L.μ.E).2 i) →
    0 < i → 0 < properCols (cellProfile L.μ.E).2 jk →
    i < L.μ.period → properCols (cellProfile L.μ.E).2 jk < L.μ.period →
    i + properCols (cellProfile L.μ.E).2 jk = L.μ.period - L.w →
    ∃ (jZ : Fin (cellProfile (twoCopy L.μ)).1)
      (jZ' : Fin (cellProfile (SkewGluing.rotate (twoCopy L.μ))).1) (σ : ℚ), (σ = 1 ∨ σ = -1) ∧
      cofaceG (cellProfile (SkewGluing.rotate (twoCopy L.μ))).2 jZ' =
        (σ : FractionRing Lambda) * cofaceG (cellProfile (twoCopy L.μ)).2 jZ ∧
      properCols (cellProfile (twoCopy L.μ)).2 jZ =
        L.μ.period + properCols (cellProfile L.μ.E).2 jk ∧
      properCols (cellProfile (SkewGluing.rotate (twoCopy L.μ))).2 jZ' =
        L.μ.period + properCols (cellProfile L.μ.E).2 jk

/-- **`EmptyAmplified`** from `ph:ordinary-two-copy` at an empty finer. -/
theorem emptyAmplifiedCur_of (hT : EmptyTwoCopyPairCur) : EmptyAmplifiedCur := by
  intro n F H χ ψ L jk jk' i hc hcurE hsh hW hjk' hine hine' hσ hi0 hj0 hir hjr hrel
  obtain ⟨jZ, jZ', σ, -, heq, hjZ, hjZ'⟩ :=
    hT n F H χ ψ L jk jk' i hc hcurE hsh hW hjk' hine hine' hσ hi0 hj0 hir hjr hrel
  have hμ := L.legal
  have he : L.μ.IsLegalEmpty := ⟨hμ, hW⟩
  have hca := he.case_a
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := hμ.period_toNat_cast
  have hNJ : span L.μ.E = L.μ.period.toNat := by have := he.span_eq; omega
  obtain ⟨hN, two, hXp, hYZ, hXZ⟩ := twoCopy_comparison_empty hμ hW (r := L.μ.period.toNat) rfl
  have hZ := isConnectedSkew_twoCopy hμ (μ := L.μ)
  have hroot : ∀ χ' : Chart, χ'.IsProperLegal → χ'.IsChartOf (twoCopy L.μ) →
      ((L.μ.period.toNat : ℕ) : ℤ) ∣ χ'.period := by
    intro χ' h1 h2
    rw [hrz]
    exact (show (Chart.mk L.V L.μ).IsSourceMinimal (Chart.mk L.V L.μ).parent from L.minimal)
      |>.outer_period_dvd hc.2.2.2.1 row2_connected (by decide) h1 h2
  have hZn : (twoCopy L.μ).card ≤ n := by
    have hdom : ∃ d ∈ L.V, d + (0, 1) ∈ L.V := by
      by_contra hno
      push Not at hno
      exact landing_outer_not_column_cur L (column_of_no_domino L.connV hno)
    obtain ⟨d, hd, hd'⟩ := hdom
    have := card_twoCopy_le (μ := L.μ) hca L.connV.2.1 hd hd'
    have hE : L.E.card < n := hc.2.2.2.2.2
    change (twoCopy L.μ).card ≤ n
    exact this.trans (le_of_lt hE)
  have hr1 : 1 ≤ L.μ.period.toNat := by have := hμ.period_pos; omega
  obtain ⟨w, hw⟩ := amplified_any hZ hN (v := 0) (by omega) (p := L.μ.period.toNat) (q := 0)
    le_rfl (by omega) le_rfl two hXp hroot jZ jZ' heq
    (by rw [hjZ]; push_cast; omega) (by rw [hjZ']; push_cast; omega)
    (by rw [hjZ, hjZ']; push_cast; rw [hrz]; ring)
    (by rw [hN, hjZ]; push_cast; omega) (by rw [hN, hjZ']; push_cast; omega)
    hc.1.joint hZn
  obtain ⟨w', hw'⟩ := rotate_of_windows hZ hμ.1.1 (r := L.μ.period.toNat) (by omega)
    (by omega) hYZ hXZ hw
  exact Or.inl (rotate_equivTranslate_of_diagram hμ (Or.inl hca) hw')

end SkewRibbonRecognition
