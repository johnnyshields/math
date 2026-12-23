-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/ExitsAll.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/ExitsAll.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/ExitsAll.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CoprimeExit
import SkewRibbonPeriod.Reduction.RegroupAssemble
import SkewRibbonPeriod.Reduction.CoreChartAll
import SkewRibbonPeriod.Reduction.RibbonMixed
import SkewRibbonPeriod.Reduction.OuterIndependentMin
import SkewRibbonPeriod.Reduction.LineEntryI
import SkewRibbonPeriod.Reduction.Reduction

/-!
# The coprime, nonline-outer and line-entry exits for arbitrary marks

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`; `prop:line-entry`, `cor:nonline-outer-exit`, `prop:coprime-exit`,
`thm:reduction`).

The ordinary-mark exits are extended to mixed marks.  A positive mixed mark has distinct phases,
so it needs the distinct-phase core chart (`MixedCoreChart`, `lem:marked-core`) and the regrouped
presentation (`RegroupMixed`, `lem:regroup` in the mixed reading).  `lineEntry`,
`nonlineOuterExit` and `coprimeExit` discharge the corresponding binders of `reduction`, and
`reduction_of_exits` is `thm:reduction` with the outer-independent minimality proved
(`outerIndependentMinimality`) and the ordinary regrouping proved (`regroupOrd`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`lem:regroup`, mixed marks** (statement). -/
def RegroupMixed : Prop :=
  ∀ (ω : MarkedInner) (D₁ V : Diagram) (B : ℕ), ω.IsLegal → ω.W.Nonempty →
    ω.case.IsMixed → IsConnectedSkew D₁ → IsConnectedSkew V → IsLine V → V.card = B →
    2 ≤ B → RegroupInst ω D₁ V B

theorem regroupAt_of_pos (hRM : RegroupMixed) {ω : MarkedInner} (hω : ω.IsLegal)
    (hW : ω.W.Nonempty) : RegroupAt ω := by
  by_cases hm : ω.case.IsMixed
  · exact fun D₁ V B hD₁ hV hVl hVB hB2 => hRM ω D₁ V B hω hW hm hD₁ hV hVl hVB hB2
  · exact regroupAt_of_ord regroupOrd hω hW hm

/-- **`prop:line-entry` (i).** -/
theorem lineEntry (hM : MixedCoreChart) : LineEntry := by
  intro n F H χ χ' c hnd _ hk hk' hD
  obtain ⟨h1, h2⟩ := c.not_dvd_int hnd
  exact line_entry_i c (coreChartPair_distinct_all hM c.minF.1 c.minH.1 c.minF.2.1 c.minH.2.1
    hk hk' c.schur) h1 h2 hD

/-- **`cor:nonline-outer-exit`**, for any positive or empty fine mark: a positive distinct source
mark with a nonline ribbon outer is excluded. -/
theorem nonline_outer_exit_any (hAR : AlignedReconstruction) (hM : MixedCoreChart)
    (hRM : RegroupMixed) {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    (hnd : ¬ c.q ∣ c.p) (hk : markKind χ.ω = .distinct) (hnl : ¬ IsLine χ.D) : False := by
  obtain ⟨h1, h2⟩ := c.not_dvd_int hnd
  obtain ⟨A, B, g, hpA, hqB, hcop, hB2, hBA, hg⟩ := gcd_data c.q_pos c.q_lt_p hnd
  have hper : c.p * B = c.q * A := by rw [hpA, hqB]; ring
  have hperZ : (B : ℤ) * χ.period = A * χ'.period := by
    have e1 : (c.p : ℤ) = χ.period := Int.toNat_of_nonneg c.minF.1.2.2.2.period_pos.le
    have e2 : (c.q : ℤ) = χ'.period := Int.toNat_of_nonneg c.minH.1.2.2.2.period_pos.le
    rw [← e1, ← e2]
    exact_mod_cast (by rw [mul_comm B, mul_comm A]; exact hper)
  have hRI := regroupAt_of_pos hRM c.minF.1.2.2.2 (markKind_distinct_W hk)
  by_cases hk' : markKind χ'.ω = .distinct
  · exact exit_of_decomp hAR outerIndependentMinimality c hRI hB2 (by omega) hperZ
      (line_entry_iii c (coreChartPair_distinct_all hM c.minF.1 c.minH.1 c.minF.2.1 c.minH.2.1
        hk hk' c.schur) h1 h2 hcop hB2 hper hnl)
  · exact exit_of_decomp hAR outerIndependentMinimality c hRI hB2 (by omega) hperZ
      (line_entry_iii c (coreChartPair_distinct_collapse_all hM c.minF.1 c.minH.1 c.minF.2.1
        c.minH.2.1 hk hk' c.schur) h1 h2 hcop hB2 hper hnl)

/-- **`cor:nonline-outer-exit`.** -/
theorem nonlineOuterExit (hAR : AlignedReconstruction) (hM : MixedCoreChart)
    (hRM : RegroupMixed) : NonlineOuterExit := fun c hnd hk _ hnl =>
  nonline_outer_exit_any hAR hM hRM c hnd hk hnl

/-- **`prop:line-entry` (ii).**  A line source outer at a positive distinct source mark, with a
coincident or empty fine mark, gives a ribbon `C`. -/
theorem line_entry_ii_all (hM : MixedCoreChart) {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (hnd : ¬ c.q ∣ c.p) (hk : markKind χ.ω = .distinct)
    (hk' : markKind χ'.ω ≠ .distinct) (hD : IsLine χ.D) : interior χ'.D = ∅ := by
  obtain ⟨h1, h2⟩ := c.not_dvd_int hnd
  exact line_entry_ii c (coreChartPair_distinct_collapse_all hM c.minF.1 c.minH.1 c.minF.2.1
    c.minH.2.1 hk hk' c.schur) h1 h2 hD

/-- **`prop:coprime-exit`.** -/
theorem coprimeExit (hAR : AlignedReconstruction) (hRC : RibbonClassification)
    (hM : MixedCoreChart) (hRM : RegroupMixed) : CoprimeExit := by
  intro n F H χ χ' c hcop
  have hR := ribbonPeriodAgreement hRC
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hq2 : 2 ≤ c.q := by
    have := c.minH.1.2.2.2.period_pos
    have := period_ge_two c.minH.1
    unfold Comparison.q; omega
  have hpair := coreChartPair_all hM c.minF.1 c.minH.1 c.minF.2.1 c.minH.2.1 c.schur
  obtain ⟨hEr, -⟩ := coprime_natives_ribbon c.minF.1 c.minH.1 c.joint c.area hFc hHc hpair hcop
    hq2 c.q_lt_p
  rcases markKind_cases χ.ω with hk | hk | hk
  · exact comparison_false_empty_mark hR c hEr ⟨c.minF.1.2.2.2, W_eq_empty_of_markKind_empty hk⟩
  · have hord := not_mixed_of_ne_distinct c.minF.1 (by rw [hk]; decide)
    have hW : χ.ω.W.Nonempty := by
      by_contra h
      have hW : χ.ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have : χ.ω.width = 0 := by simp [MarkedInner.width, span, contents, hW]
      unfold markKind at hk
      rw [if_pos this] at hk
      cases hk
    exact markKind_ne_coincident_of_ribbon ⟨c.minF.1.2.2.2, hW⟩ hord hEr hk
  · have hRI := regroupAt_of_pos hRM c.minF.1.2.2.2 (markKind_distinct_W hk)
    by_cases hk' : markKind χ'.ω = .distinct
    · exact coprime_exit_distinct hAR outerIndependentMinimality hR c
        (coreChartPair_distinct_all hM c.minF.1 c.minH.1 c.minF.2.1 c.minH.2.1 hk hk' c.schur)
        hRI hcop
    · exact coprime_exit_distinct hAR outerIndependentMinimality hR c
        (coreChartPair_distinct_collapse_all hM c.minF.1 c.minH.1 c.minF.2.1 c.minH.2.1 hk hk'
          c.schur) hRI hcop

/-- **`thm:reduction`**, with the coprime, nonline-outer and line-entry exits and the
outer-independent minimality discharged. -/
theorem reduction_of_exits (hAR : AlignedReconstruction) (hRC : RibbonClassification)
    (hM : MixedCoreChart) (hRM : RegroupMixed) (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hTwo : TwoCoincidentExit) (hOne : OneCoincidentExit)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction hAR outerIndependentMinimality (coprimeExit hAR hRC hM hRM) hEmp hZ1 hZ2 hTwo hOne
    (nonlineOuterExit hAR hM hRM) (lineEntry hM) c

end SkewRibbonPeriod
