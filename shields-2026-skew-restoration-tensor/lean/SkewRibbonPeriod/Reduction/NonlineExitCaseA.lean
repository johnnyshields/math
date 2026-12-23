-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/NonlineExitCaseA.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/NonlineExitCaseA.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/NonlineExitCaseA.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.LineEntryIII
import SkewRibbonPeriod.Reduction.NonlineExit
import SkewRibbonPeriod.Reduction.CoreChartCases
import SkewRibbonPeriod.Reduction.RegroupRow

/-!
# `cor:nonline-outer-exit` for case-(a) marks

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `cor:nonline-outer-exit`) with `prop:line-entry`(iii) and `lem:regroup`.

For two positive distinct case-(a) marks and a nonline ribbon outer `D`, `line_entry_iii` writes
`D = D₁ ∘_∅ V_B`, and `nonline_outer_exit` (from `RegroupStatement`, `AlignedReconstruction` and
`OuterIndependentMinimality`) excludes the comparison.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem gcd_data {p q : ℕ} (hq : 0 < q) (hlt : q < p) (hnd : ¬ q ∣ p) :
    ∃ A B g : ℕ, p = A * g ∧ q = B * g ∧ Nat.Coprime A B ∧ 2 ≤ B ∧ B < A ∧ 0 < g := by
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_right _ hq
  obtain ⟨A, hA⟩ := Nat.gcd_dvd_left p q
  obtain ⟨B, hB⟩ := Nat.gcd_dvd_right p q
  set g := Nat.gcd p q with hgd
  have hcop : Nat.Coprime A B := by
    have := Nat.coprime_div_gcd_div_gcd (m := p) (n := q) hg
    have hA' : p / g = A := by rw [hA]; exact Nat.mul_div_cancel_left _ hg
    have hB' : q / g = B := by rw [hB]; exact Nat.mul_div_cancel_left _ hg
    rwa [← hgd, hA', hB'] at this
  have hBA : B < A := by
    by_contra h
    push Not at h
    have : g * A ≤ g * B := Nat.mul_le_mul_left _ h
    omega
  have hB2 : 2 ≤ B := by
    by_contra h
    have hB0 : B ≠ 0 := by rintro rfl; simp at hB; omega
    have hB1 : B = 1 := by omega
    subst hB1
    exact hnd ⟨A, by rw [hA, hB]; ring⟩
  exact ⟨A, B, g, by rw [hA]; ring, by rw [hB]; ring, hcop, hB2, hBA, hg⟩

theorem markKind_distinct_W {ω : MarkedInner} (hk : markKind ω = .distinct) : ω.W.Nonempty := by
  by_contra h
  have hW : ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have : ω.width = 0 := by simp [MarkedInner.width, span, contents, hW]
  unfold markKind at hk
  rw [if_pos this] at hk
  cases hk

/-- `lem:regroup` for a positive ordinary mark: the legality of the regrouped mark beyond the
case-(a) row (`regroupInst_row`), i.e. the column, case-(b) and empty-copy instances. -/
def RegroupOrd : Prop :=
  ∀ (ω : MarkedInner) (D₁ V : Diagram) (B : ℕ), ω.IsLegal → ω.W.Nonempty →
    ¬ ω.case.IsMixed → IsConnectedSkew D₁ → IsConnectedSkew V → IsLine V → V.card = B →
    2 ≤ B → RegroupInst ω D₁ V B

/-- The conclusion of `lem:regroup` at one mark, for every line `V` of at least two cells. -/
def RegroupAt (ω : MarkedInner) : Prop :=
  ∀ (D₁ V : Diagram) (B : ℕ), IsConnectedSkew D₁ → IsConnectedSkew V → IsLine V → V.card = B →
    2 ≤ B → RegroupInst ω D₁ V B

theorem regroupAt_of_ord (hRegOrd : RegroupOrd) {ω : MarkedInner} (hω : ω.IsLegal)
    (hW : ω.W.Nonempty) (hord : ¬ ω.case.IsMixed) : RegroupAt ω :=
  fun D₁ V B hD₁ hV hVl hVB hB2 => hRegOrd ω D₁ V B hω hW hord hD₁ hV hVl hVB hB2

/-- **The closing step of the exits.**  A decomposition `D = D₁ ∘_∅ V_B` of the outer, with
periods in the ratio `A / B`, `A ≥ 2`, `B ≥ 2`, is excluded (`nonline_outer_exit`). -/
theorem exit_of_decomp (hAR : AlignedReconstruction) (hOIM : OuterIndependentMinimality)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    (hRI : RegroupAt χ.ω) {A B : ℕ} (hB2 : 2 ≤ B)
    (hA2 : 2 ≤ A) (hperZ : (B : ℤ) * χ.period = A * χ'.period)
    (hdec : (∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
      χ.D = translate v ((emptyMarkH (rowCells 0 (B : ℤ))).compose D₁)) ∨
    (∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
      χ.D = translate v ((emptyMarkH (antitranspose (rowCells 0 (B : ℤ)))).compose D₁))) :
    False := by
  rcases hdec with ⟨D₁, v, hD₁, hI₁, hc₁, hv⟩ | ⟨D₁, v, hD₁, hI₁, hc₁, hv⟩
  · have hV : IsConnectedSkew (rowCells 0 (B : ℤ)) := isConnectedSkew_rowCells (by omega)
    have hVl : IsLine (rowCells 0 (B : ℤ)) := Or.inl ⟨0, fun x hx => (mem_rowCells.mp
      (show (x.1, x.2) ∈ rowCells 0 (B : ℤ) from hx)).1⟩
    have hVB : (rowCells 0 (B : ℤ)).card = B := by
      have := card_rowCells B; simpa using this
    refine nonline_outer_exit (A := A) (B := B) hAR hOIM c ⟨v, hv⟩ hD₁ hc₁ hI₁ hV hVl hVB hB2
      hA2 hperZ (hRI D₁ _ B hD₁ hV hVl hVB hB2)
  · have hV0 : IsConnectedSkew (rowCells 0 (B : ℤ)) := isConnectedSkew_rowCells (by omega)
    have hV : IsConnectedSkew (antitranspose (rowCells 0 (B : ℤ))) :=
      isConnectedSkew_antitranspose hV0
    have hVl : IsLine (antitranspose (rowCells 0 (B : ℤ))) :=
      isLine_antitranspose (Or.inl ⟨0, fun x hx => (mem_rowCells.mp
        (show (x.1, x.2) ∈ rowCells 0 (B : ℤ) from hx)).1⟩)
    have hVB : (antitranspose (rowCells 0 (B : ℤ))).card = B := by
      rw [card_antitranspose]; have := card_rowCells B; simpa using this
    exact nonline_outer_exit (A := A) (B := B) hAR hOIM c ⟨v, hv⟩ hD₁ hc₁ hI₁ hV hVl hVB hB2
      hA2 hperZ (hRI D₁ _ B hD₁ hV hVl hVB hB2)

/-- **`cor:nonline-outer-exit`, case-(a) marks.** -/
theorem nonline_outer_exit_caseA (hAR : AlignedReconstruction)
    (hOIM : OuterIndependentMinimality) (hRegOrd : RegroupOrd) {n : ℕ} {F H : Diagram}
    {χ χ' : Chart} (c : Comparison n F H χ χ') (hnd : ¬ c.q ∣ c.p)
    (hord : ¬ χ.ω.case.IsMixed) (hord' : ¬ χ'.ω.case.IsMixed)
    (hk : markKind χ.ω = .distinct) (hk' : markKind χ'.ω = .distinct) (hnl : ¬ IsLine χ.D) :
    False := by
  obtain ⟨h1, h2⟩ := c.not_dvd_int hnd
  obtain ⟨A, B, g, hpA, hqB, hcop, hB2, hBA, hg⟩ := gcd_data c.q_pos c.q_lt_p hnd
  have hd := coreChartPair_distinct_ord c.minF.1 c.minH.1 c.minF.2.1 c.minH.2.1 hord hord' hk hk' c.schur
  have hper : c.p * B = c.q * A := by rw [hpA, hqB]; ring
  have hperZ : (B : ℤ) * χ.period = A * χ'.period := by
    have e1 : (c.p : ℤ) = χ.period := Int.toNat_of_nonneg c.minF.1.2.2.2.period_pos.le
    have e2 : (c.q : ℤ) = χ'.period := Int.toNat_of_nonneg c.minH.1.2.2.2.period_pos.le
    rw [← e1, ← e2]
    exact_mod_cast (by rw [mul_comm B, mul_comm A]; exact hper)
  exact exit_of_decomp hAR hOIM c
    (regroupAt_of_ord hRegOrd c.minF.1.2.2.2 (markKind_distinct_W hk) hord) hB2 (by omega) hperZ
    (line_entry_iii c hd h1 h2 hcop hB2 hper hnl)

end SkewRibbonPeriod
