-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/AmplifiedExitMarked.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/AmplifiedExitMarked.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/AmplifiedExitMarked.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.AmplifiedExitCur
import SkewRibbonRecognition.Boundary.AmplifiedCoreMarked
import SkewRibbonRecognition.Children.OrdinaryFirstResponseMarked

/-!
# The ordinary amplified exit with the mark-factor ratio

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ge:ordinary-amplified`,
`ph:ordinary-two-copy`: `OrdinaryAmplifiedCur` from the `G`-equation at `Z`, with the pair and the
equation carrying `ρ = A_{s,0}(W) / A_{v,t}(W)`.

* `OrdinaryTwoCopyPairMarked`, `OrdinaryAmplifiedMarked`, `ordinaryAmplifiedMarked_of`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`ph:ordinary-two-copy`, the `G`-equation with the mark-factor ratio.** -/
def OrdinaryTwoCopyPairMarked : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
    BranchCtx n F H χ ψ L → CurrentEq L → (∀ σ, OrdinaryShape L s.toNat t.toNat σ) →
    L.μ.W.Nonempty → L.μ.case = .a → L.μ.IsPhases s t →
    OrdinaryPairMarked L.μ s t L.δ jk jk' i → PrivatePair L.μ s t L.δ jk i →
    ∃ (jZ : Fin (cellProfile (twoCopy L.μ)).1)
      (jZ' : Fin (cellProfile (SkewGluing.rotate (twoCopy L.μ))).1) (σ : ℚ),
      cofaceG (cellProfile (SkewGluing.rotate (twoCopy L.μ))).2 jZ' =
        (σ : FractionRing Lambda) *
          (algebraMap Lambda (FractionRing Lambda) (markCofactor L.μ.W s 0) /
            algebraMap Lambda (FractionRing Lambda) (markCofactor L.μ.W L.μ.width t)) *
          cofaceG (cellProfile (twoCopy L.μ)).2 jZ ∧
      properCols (cellProfile (twoCopy L.μ)).2 jZ =
        L.μ.period + properCols (cellProfile L.μ.E).2 jk ∧
      properCols (cellProfile (SkewGluing.rotate (twoCopy L.μ))).2 jZ' =
        L.μ.period + properCols (cellProfile L.μ.E).2 jk + ((L.μ.width : ℤ) - s - t)

/-- **`ge:ordinary-amplified`** with the marked pair. -/
def OrdinaryAmplifiedMarked : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ)
    (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) (hph : L.μ.IsPhases s t),
    BranchCtx n F H χ ψ L → CurrentEq L → (∀ σ, OrdinaryShape L s.toNat t.toNat σ) →
    type_of% (ordinary_twoCopy_coframes L.legal hW hca hph) →
    OrdinaryPairMarked L.μ s t L.δ jk jk' i → PrivatePair L.μ s t L.δ jk i →
    Reflection L ∨ ImprovingChart L

theorem ordinaryAmplifiedMarked_of (hT : OrdinaryTwoCopyPairMarked) : OrdinaryAmplifiedMarked := by
  intro n F H χ ψ L s t jk jk' i hW hca hph hc hcurE hsh _ hpair hpriv
  obtain ⟨jZ, jZ', σ, heq, hjZ, hjZ'⟩ :=
    hT n F H χ ψ L s t jk jk' i hc hcurE hsh hW hca hph hpair hpriv
  have hpair' := hpair
  unfold OrdinaryPairMarked OrdinaryPairMarkedQ at hpair'
  obtain ⟨-, -, -, -, -, -, -, hiε, hjε, hvi, hvj, hw⟩ := hpair'
  obtain ⟨hm1, hm2, hm1v, hm2v⟩ := markCofactor_data L.legal hca hph hW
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
  obtain ⟨w, hw⟩ := amplified_any_marked hZ hN hvr (p := L.μ.period.toNat + s.toNat) (q := t.toNat)
    (by omega) (by omega) (by omega) two hXp hroot hm1 hm2 hm1v hm2v jZ jZ' heq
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

end SkewRibbonRecognition
