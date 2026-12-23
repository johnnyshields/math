/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpBalancedBands
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpBalancedGap
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpBalancedChart
import SkewRestorationBash.Exit.BalancedPrivateExclusion

/-!
# The private stationarity of the balanced spanning two-tail sector

The exact bands of the mate are the normalized inverses of the live and zero candidate boards, and
the two gaps between them are equal.  So the marked bands of the mate are
`Z - e k • Ucor` in the forward reading and `Z' - e k • Ucor` in the turned one, with `e k` the
live bit, `Ucor` minus the common gap, and defect zero.  Private stationarity then follows from the
exclusion at the active span, `BalancedBandsExcluded`, which is stated for every marked-band
decomposition and is the single named input.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **Private stationarity of the mate, balanced sector with a spanning zero board, from the
exclusion at the active span.**  Intermediate form, not the delivered closer: `hExcl`, the
exclusion `BalancedBandsExcluded` for this mate, is the single named input.  The cut hypotheses
are those produced by `ordinary_one_tail_original_grid`, with no extra cut assumptions. -/
theorem tts_balanced_private_of_excluded {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hj₀M : j₀ < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j₀ = true)
    (hExcl : BalancedBandsExcluded χ.ω χ.D H hH hNH) :
    OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width := by
  classical
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hωL.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  obtain ⟨U, x, y, a, t', V, Z, Vo, Zo, hgF, hgR, hU, hUw, hcal, ha, ht', hxU, hyU, hV, hZr, hZc,
      hVo, hZo, hVt, hZt, hVt', hZt', hbands⟩ :=
    tts_balanced_pin_bands hχ hW hHH hI hH hs hph hTT hNF hNH hna hj₀ hj₀M hlf
  obtain ⟨hgF', hgR', hgap⟩ := tts_candidate_gaps_equal hH hU (oneTailOriginalRead H hH hNH false).top
    (oneTailOriginalRead H hH hNH true).top hN hpw (by omega) cH cHr hUw hSH hxU hyU hcal a t'
    ha ht' V Z Vo Zo hV hZr hZc hVo hZo hVt hVt' hZt hZt'
  let Gf := toeplitzGaugeUnit (χ.ω.width + 1) hgF
  let Gr := toeplitzGaugeUnit (χ.ω.width + 1) hgR
  let K : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField :=
    normalizedInverse Gf V.physicalInverse - normalizedInverse Gf Z.physicalInverse
  have hKt : normalizedInverse Gr Vo.physicalInverse - normalizedInverse Gr Zo.physicalInverse = K :=
    hgap.symm
  refine ordinary_private_stationary_of_marked_bands hωL hp2 hph hχ.1.1 hI hM hH hs hNF hNH
    (normalizedInverse Gf Z.physicalInverse) (normalizedInverse Gr Zo.physicalInverse) (-K)
    (fun _ => 0) (fun k => if ordinarySourceLiveBit χ.D k = true then 1 else 0) ?_ ?_ hExcl
  · intro k hk hkM
    obtain ⟨hl, hz⟩ := hbands k hk hkM
    cases hb : ordinarySourceLiveBit χ.D k
    · obtain ⟨b1, b2⟩ := hz hb
      simp only [Bool.false_eq_true, if_false, zero_smul, sub_zero, add_zero]
      exact ⟨b1, b2⟩
    · obtain ⟨b1, b2⟩ := hl hb
      simp only [if_true, one_smul, neg_neg, add_zero, sub_zero]
      constructor
      · rw [b1]; simp only [K]; abel
      · rw [b2, ← hKt]; abel
  · intro j _ x y _
    rfl

/-- **The chart of the mate of a balanced source with a spanning zero board, from the exclusion at
the active span.**  Intermediate form, not the delivered closer: `hExcl` is the single named
input. -/
theorem tts_balanced_chart_of_excluded {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hj₀M : j₀ < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j₀ = true)
    (hExcl : BalancedBandsExcluded χ.ω χ.D H hH hNH) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty ∧
      ψ.period = (χ.ω.period.toNat : ℤ) :=
  tts_balanced_chart_of_private hχ hW hHH hI hH hs hph hTT hNF hNH hna hj₀ hj₀M hlf
    (tts_balanced_private_of_excluded hχ hW hHH hI hH hs hph hTT hNF hNH hna hj₀ hj₀M hlf hExcl)

end SkewRestorationBash
