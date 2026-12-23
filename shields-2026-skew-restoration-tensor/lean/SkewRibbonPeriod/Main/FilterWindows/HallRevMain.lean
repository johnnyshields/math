-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/HallRevMain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/HallRevMain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/HallRevMain.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.HallRevDeck
import SkewRibbonPeriod.Main.FilterWindows.HallDeckMain

/-!
# `HallOrdDeckRev`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Type and clock compatibility"
(`prop:clocks`, first paragraph of the proof: "interchange parents for the reverse ordered case")
and section "The complete scalar and its second channel" (`lem:boolean`, last sentence).

The ordinary zero `𝔇_p(α) s = 0` lies at the horizon `p = A g`, above the period `q = B g` of the
parent of the smaller chart.  That parent has `𝒫(g, c)` and `q`-periodic boundary words
(`wholeParentP_both`, `words_periodic_of_chart_all`), carries the actual template of the smaller
chart, and its lists at the sum horizon `p + q` are those at `p` (`horizon_lists_rev`).  The Hall
zero at `p + q` and the ordinary zero at `p` then contradict `hall_ord_deck_rev`.  Cases (b) and
(c) are read on the antitranspose through `zeros_anti`.

`hallOrdDeckRev` is unconditional, and with `hallOrdDeck` it gives `typeCompat`, `clockIdentity`,
`booleanQState` and `ordBooleanLimit`.

**Differs from the paper's route.**  The paper interchanges the two parents verbatim; here the
interchanged deck is a separate statement over the data of the smaller chart's parent
(`hall_ord_deck_rev`), since the swapped pair is not a `Comparison`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan SkewMarkedFactor Response CapTemplate

/-- The boundary words of the antitranspose are periodic when those of the diagram are. -/
theorem words_periodic_anti {S : Diagram} {r P : ℕ} (hSc : IsConnectedSkew S) (hr0 : 0 < r)
    (h : ∀ k : ℤ, (r : ℤ) < k → k + (P : ℤ) < (span S : ℤ) - r →
      wordA S (k + (P : ℤ)) = wordA S k ∧ wordB S (k + (P : ℤ)) = wordB S k) :
    ∀ k : ℤ, (r : ℤ) < k → k + (P : ℤ) < (span (antitranspose S) : ℤ) - r →
      wordA (antitranspose S) (k + (P : ℤ)) = wordA (antitranspose S) k ∧
        wordB (antitranspose S) (k + (P : ℤ)) = wordB (antitranspose S) k := by
  intro k hk hkp
  rw [span_antitranspose] at hkp
  obtain ⟨h1, h2⟩ := h k hk hkp
  have hr0' : (0 : ℤ) < r := by exact_mod_cast hr0
  have hP0 : (0 : ℤ) ≤ P := by positivity
  have a1 : (1 : ℤ) ≤ k := by omega
  have a2 : k < (span S : ℤ) := by omega
  have b1 : (1 : ℤ) ≤ k + (P : ℤ) := by omega
  have b2 : k + (P : ℤ) < (span S : ℤ) := by omega
  rw [wordA_antitranspose hSc b1 b2, wordA_antitranspose hSc a1 a2,
    wordB_antitranspose hSc b1 b2, wordB_antitranspose hSc a1 a2]
  exact ⟨by rw [h2], by rw [h1]⟩

/-- The active indices of an actual template lie in `[0, r]`. -/
theorem actualBase_bounds {S : Diagram} {r a g : ℕ} {σ τ : ℤ} {T : CapTemplate}
    (d : ActualBase S r a g σ τ T) : 0 ≤ σ ∧ σ ≤ r ∧ 0 ≤ τ ∧ τ ≤ r := by
  have hA := d.hA
  have hcr := d.hc
  have hs : 0 ≤ σ ∧ σ ≤ r := by
    by_cases hk : T.kind = .ordinaryRow
    · obtain ⟨-, h1, h2⟩ := hA.sigma_row hk
      rw [d.hσ] at h1 h2; rw [hcr] at h2; exact ⟨h1, h2⟩
    · have h1 := hA.sigma_col hk
      have h2 : σ ∈ refColsOf S ((a * g : ℕ) : ℤ) r := by
        rw [← d.e2, ← d.hσ]; exact h1
      exact refColsOf_range h2
  have ht : 0 ≤ τ ∧ τ ≤ r := by
    by_cases hk : T.kind = .ordinaryColumn
    · have h1 := hA.tau_col hk
      have h2 : τ ∈ lowRowsOf S ((a * g : ℕ) : ℤ) r := by
        rw [← d.e3, ← d.hτ]; exact h1
      exact lowRowsOf_range h2
    · obtain ⟨-, h1, h2⟩ := hA.tau_row hk
      rw [d.hτ] at h1 h2; rw [hcr] at h2; exact ⟨h1, h2⟩
  exact ⟨hs.1, hs.2, ht.1, ht.2⟩

/-- **The reverse ordered case** (`prop:clocks`, "interchange parents"): a competing chart and a
larger chart with an ordinary zero at `p` and Hall zeros at `q` and `q + p` cannot coexist. -/
theorem hallOrdDeckRev : HallOrdDeckRev := by
  intro n F H χ χ' c A B g L r σ τ x _ _ α hα _ hHpq
  have hFc := connected_source x
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hP := (wholeParentP_both c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hB2 x.hcop x.hspan x.hr0
    x.hrg).2
  have hSc : IsConnectedSkew χ'.parent := hP.1
  have hPH : HasPHeights χ'.parent g r := hP.hasPHeights
  obtain ⟨t0, hHt⟩ := c.minH.2.1
  have hspanH : span H = L * g + r := by
    rw [← x.hspan]; exact (span_eq_of_cellSchur_eq hFc hHc c.schur).symm
  have hspanP : span χ'.parent = L * g + r := by rw [← hspanH, hHt, span_translate]
  have hsch : (cellProfile χ'.parent).2.schur = (cellProfile F).2.schur := by
    rw [← cellSchur_of_isConnectedSkew hFc, c.schur, cellSchur_of_isConnectedSkew hHc, hHt,
      cellProfile_translate hSc]
  have hr0 := x.hr0
  have hrg := x.hrg
  have hg : 0 < g := by omega
  have hBA := x.hBA
  have hAL := two_A_le_L c x.hpA x.hspan x.hrg
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hW : χ'.ω.W.Nonempty := by
    by_contra hne
    have hW0 : χ'.ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have : markKind χ'.ω = .empty := by
      unfold markKind
      have : χ'.ω.width = 0 := by simp [MarkedInner.width, span, contents, hW0]
      simp [this]
    rw [x.hd2] at this
    exact absurd this (by decide)
  have hper : χ'.ω.period = ((B * g : ℕ) : ℤ) := by
    have h1 : c.q = χ'.period.toNat := rfl
    have h2 : χ'.period = χ'.ω.period := rfl
    have := c.minH.1.2.2.2.period_pos
    have hqB := x.hqB
    omega
  have hA2 : 2 ≤ B := x.hB2
  have hwords := words_periodic_of_chart_all c.minH.1 hW x.hCl hper hP hr0
  have hα' : clockDer (A * g) α (cellProfile χ'.parent).2.schur = 0 := by
    rw [hsch, ← x.hpA]; exact hα
  have hHpq' : Response.hallDer ((B + A) * g) (cellProfile χ'.parent).2.schur = 0 := by
    rw [hsch, show (B + A) * g = c.q + c.p by rw [x.hpA, x.hqB]; ring]; exact hHpq
  have hAg : 0 < A * g := Nat.mul_pos (by omega) hg
  have hBAg : 0 < (B + A) * g := Nat.mul_pos (by omega) hg
  obtain ⟨hα2, hH2⟩ := zeros_anti hAg hBAg hSc hα' hHpq'
  have hSa := isConnectedSkew_antitranspose hSc
  have hwa := words_periodic_anti hSc hr0 hwords
  cases hcase : χ'.ω.case
  · obtain ⟨T, hTA, hc, h1, h2, h3, h4, hU, hL, hcap, hcols, e1, e2, e3, e4, -, -⟩ :=
      capTemplate_of_chart_kind c.minH.1 hW (Or.inl hcase) x.hCl hper hA2 hspanP hr0 hrg hP
    have d : ActualBase χ'.parent r B g T.σ T.τ T :=
      ⟨hTA, hc, h1, h2, h3, h4, fun u a b => hU u a (by rw [hc] at b; exact b),
        fun u a b => hL u a (by rw [hc] at b; exact b), by rw [hc]; exact hcap,
        fun y hy => by rw [hc]; exact hcols y hy, e1, e2, e3, e4, rfl, rfl⟩
    obtain ⟨b1, b2, b3, b4⟩ := actualBase_bounds d
    exact hall_ord_deck_rev hSc hPH hspanP hr0 hrg hBA hAL hB1 hwords b1 b2 b3 b4 T d α hα' hHpq'
  · obtain ⟨T, hTA, hc, h1, h2, h3, h4, hU, hL, hcap, hcols, e1, e2, e3, e4, -, -⟩ :=
      capTemplate_of_chart_anti_kind c.minH.1 hW (Or.inl hcase) x.hCl hper hA2 hspanP hr0 hrg hP
    have d : ActualBase (antitranspose χ'.parent) r B g T.σ T.τ T :=
      ⟨hTA, hc, h1, h2, h3, h4, fun u a b => hU u a (by rw [hc] at b; exact b),
        fun u a b => hL u a (by rw [hc] at b; exact b), by rw [hc]; exact hcap,
        fun y hy => by rw [hc]; exact hcols y hy, e1, e2, e3, e4, rfl, rfl⟩
    obtain ⟨b1, b2, b3, b4⟩ := actualBase_bounds d
    exact hall_ord_deck_rev hSa hPH.antitranspose_of (by rw [span_antitranspose]; exact hspanP)
      hr0 hrg hBA hAL hB1 hwa b1 b2 b3 b4 T d (-α) hα2 hH2
  · obtain ⟨T, hTA, hc, h1, h2, h3, h4, hU, hL, hcap, hcols, e1, e2, e3, e4, -, -⟩ :=
      capTemplate_of_chart_anti_kind c.minH.1 hW (Or.inr hcase) x.hCl hper hA2 hspanP hr0 hrg hP
    have d : ActualBase (antitranspose χ'.parent) r B g T.σ T.τ T :=
      ⟨hTA, hc, h1, h2, h3, h4, fun u a b => hU u a (by rw [hc] at b; exact b),
        fun u a b => hL u a (by rw [hc] at b; exact b), by rw [hc]; exact hcap,
        fun y hy => by rw [hc]; exact hcols y hy, e1, e2, e3, e4, rfl, rfl⟩
    obtain ⟨b1, b2, b3, b4⟩ := actualBase_bounds d
    exact hall_ord_deck_rev hSa hPH.antitranspose_of (by rw [span_antitranspose]; exact hspanP)
      hr0 hrg hBA hAL hB1 hwa b1 b2 b3 b4 T d (-α) hα2 hH2
  · obtain ⟨T, hTA, hc, h1, h2, h3, h4, hU, hL, hcap, hcols, e1, e2, e3, e4, -, -⟩ :=
      capTemplate_of_chart_kind c.minH.1 hW (Or.inr hcase) x.hCl hper hA2 hspanP hr0 hrg hP
    have d : ActualBase χ'.parent r B g T.σ T.τ T :=
      ⟨hTA, hc, h1, h2, h3, h4, fun u a b => hU u a (by rw [hc] at b; exact b),
        fun u a b => hL u a (by rw [hc] at b; exact b), by rw [hc]; exact hcap,
        fun y hy => by rw [hc]; exact hcols y hy, e1, e2, e3, e4, rfl, rfl⟩
    obtain ⟨b1, b2, b3, b4⟩ := actualBase_bounds d
    exact hall_ord_deck_rev hSc hPH hspanP hr0 hrg hBA hAL hB1 hwords b1 b2 b3 b4 T d α hα' hHpq'

/-- **`TypeCompat`, unconditionally** (`prop:clocks`, first sentence). -/
theorem typeCompat : TypeCompat := typeCompat_of_rev hallOrdDeckRev

/-- **`ClockIdentity`, unconditionally** (`prop:clocks`, `eq:complementary`). -/
theorem clockIdentity : ClockIdentity := clockIdentity_of_rev hallOrdDeckRev

/-- **`BooleanQState`, unconditionally** (`lem:boolean`). -/
theorem booleanQState : BooleanQState := booleanQState_of_rev hallOrdDeckRev

/-- **The Boolean limit of `lem:boolean`, unconditionally.** -/
theorem ordBooleanLimit' : OrdBooleanLimit := ordBooleanLimit_of_rev hallOrdDeckRev

end SkewRibbonPeriod
