/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/FiberBase.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.DominoMinimumFinal
import SkewRestorationClock.Domino.PrimeDomino
import SkewRestorationClock.Domino.CanonicalStrips
import SkewRestorationClock.Domino.RegisterIff
import SkewRestorationClock.Operators.ChartVaries

/-!
# The domino base from `prop:domino-minimum`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, proof of `thm:fiber`): "For two domino outers use `prop:domino-minimum` and
`lem:register`."

* `upperEmpty_of_minimum`: in a domino base with a source minimum and canonical strips,
  `PropDominoMinimum` leaves one of the two upper Fourier supports empty.  If both were nonempty,
  the support of larger largest order, red or blue after exchanging the roles, gives an oriented
  leading pair.
* `innerSettled_of_minimum`: the inner comparison of a charted pair of domino outers with a
  source-minimal source is settled (`lem:register`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **One upper support is empty.** -/
theorem upperEmpty_of_minimum (hMin : PropDominoMinimum) {p r w : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} (hb : DominoBase p r PF PH χ χ') (hmin : χ.IsSourceMinimal χ.parent)
    (hp2 : 2 ≤ p) {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (hA : CanonicalStrips χ.parent χ'.parent PF PH S₁ S₂ S₃ S₄)
    {K' : Type} [Field K'] [Algebra LambdaField K'] {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0) (h2 : (2 : K') ≠ 0) (hsk : SkewLawData ζ w S₁ S₂ S₃ S₄) :
    UpperEmpty (redMat S₁ S₂ S₃) (blueMat S₁ S₂ S₄) := by
  by_contra hne
  have : NeZero p := ⟨by omega⟩
  have hboth : BothLevels (redMat S₁ S₂ S₃) (blueMat S₁ S₂ S₄) := by
    unfold UpperEmpty at hne
    rw [not_or, not_not, not_not] at hne
    exact hne
  obtain ⟨cd, h, b, hh, hb', hhne, hDr, hbne, hBr, hred, hblue, -⟩ :=
    leading_domino_of hp2 hζ hpK h2 hsk hboth.1 hboth.2
  have hgZ := greatestReach_eq hh hhne hDr
  have hgB := greatestReach_eq hb' hbne hBr
  have hSZ : (levelSupport ζ (constMat (redMat S₁ S₂ S₃)) p h).Nonempty :=
    levelSupport_nonempty hζ _ hh hhne
  obtain ⟨a, haU, hamax⟩ := Set.exists_max_image
    (levelSupport ζ (constMat (redMat S₁ S₂ S₃)) p h ∪
      levelSupport ζ (constMat (blueMat S₁ S₂ S₄)) p b) addOrderOf (Set.toFinite _)
    (hSZ.mono Set.subset_union_left)
  rcases haU with ha | ha
  · refine hMin p r PF PH χ χ' hb hmin S₁ S₂ S₃ S₄ hA K' ζ hζ hpK h2 _ _
      ⟨Or.inl ⟨rfl, rfl⟩, hboth, ⟨a, ?_, fun y hy => hamax y ?_⟩⟩
    · rw [hgZ]; exact ha
    · rw [hgZ, hgB] at hy; exact hy
  · refine hMin p r PF PH χ χ' hb hmin S₁ S₂ S₃ S₄ hA K' ζ hζ hpK h2 _ _
      ⟨Or.inr ⟨rfl, rfl⟩, ⟨hboth.2, hboth.1⟩, ⟨a, ?_, fun y hy => hamax y ?_⟩⟩
    · rw [hgB]; exact ha
    · rw [hgZ, hgB] at hy
      exact Set.union_comm _ _ ▸ hy

/-- **The inner comparison of a domino base with a source minimum is settled.** -/
theorem innerSettled_of_minimum (hMin : PropDominoMinimum) {p : ℕ}
    {χ χ' : Chart} (hpair : ChartedPair p χ χ') (hmin : χ.IsSourceMinimal χ.parent)
    (hD : IsDominoOuter χ.D) (hD' : IsDominoOuter χ'.D) :
    SkewRestorationClock.InnerSettled χ χ' := by
  obtain ⟨hχ, hχ', hs⟩ := hpair
  obtain ⟨w, hp2, hw, hNF, hNH, hwid, hwid'⟩ := domino_numerics hχ hχ' hs hD hD'
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hHc := hχ'.1.isConnectedSkew_parent_of hch'
  have hVF := Operators.varies_le_two_chart hχ
  have hVH := Operators.varies_le_two_chart hχ'
  rcases rows_cases hFc hHc hs with ⟨r, PF, PH, hcF, hcH, hS⟩ | ⟨t, ht⟩
  · obtain ⟨S₁, S₂, S₃, S₄, hA⟩ :=
      exists_canonicalStrips hFc hHc hp2 hw hNF hNH hVF hVH hcF hcH
    obtain ⟨⟨ζ, hζ⟩, hpK, h2⟩ := algClosure_roots (by omega : 0 < p)
    have hsk := lem_skew_domino_of hFc hHc hp2 hw hNF hNH hVF hVH hcF hcH hS hA.1
      (AlgebraicClosure LambdaField) ζ hζ hpK
    have hbase : DominoBase p r PF PH χ χ' := ⟨⟨hχ, hχ', hs⟩, hD, hD', hcF, hcH, hS⟩
    have hue := upperEmpty_of_minimum hMin hbase hmin hp2 hA hζ hpK h2 hsk
    have hp0 : 0 < p := by omega
    rcases hue with hz | hbl
    · exact lem_register_forward_of hFc hHc hp2 hw hNF hNH hVF hVH hcF hcH hS hχ.1 hχ'.1 hch hch'
        hχ.2 hχ'.2 hwid hwid' S₁ S₂ S₃ S₄ hA.1.1 hζ hpK (redEmpty_of_levels_zero hp0 hζ hpK hz)
    · exact lem_register_forward_blue_of hFc hHc hp2 hw hNF hNH hVF hVH hcF hcH hS hχ.1 hχ'.1 hch
        hch' hχ.2 hχ'.2 hwid hwid' S₁ S₂ S₃ S₄ hA.1.1 hζ hpK
        (blueEmpty_of_levels_zero hp0 hζ hpK hbl)
  · exact innerSettled_of_translate hFc hHc hχ.1 hχ'.1 hch hch' hχ.2 hχ'.2 hwid hwid' hp2 hw hNF
      hNH ht

end SkewRestorationClock.Domino
