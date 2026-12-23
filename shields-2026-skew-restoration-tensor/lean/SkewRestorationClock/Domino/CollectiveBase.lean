/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CollectiveBase.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.Smaller

/-!
# Conditional collective generation at a domino base

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`, `lem:order-two`) and «Individual entries and the smaller pitch»
(`sec:individual`, `lem:smaller`): "At any required domino base of the given reduction, two
nonempty colors would give the smaller chart of `lem:smaller`, with the order-two case already
excluded by `lem:order-two`.  Since `q ∣ p` and `q < p`, its score is strictly better than
`(w, p + w)`.  This contradicts source minimality at that base.  Thus `lem:register` applies."

* `LemOrderTwo`: `lem:order-two`.  `LemSmaller` (module `Smaller`) is `lem:smaller`.  Neither
  is proved here; each is a hypothesis of the theorems below.
* `DominoBasePass`: a charted pair of domino outers whose parents are translates of one another,
  or whose comparison passes the generation test (`DominoPass`).
* `innerSettled_of_dominoBasePass`: for a source-minimal chart, a passing domino base has a settled
  inner comparison, from `ThmPitch`, `LemOrderTwo` and `LemSmaller`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **`lem:order-two`.**  In a domino comparison with a source minimum and both colors present,
`q ≠ 2`. -/
def LemOrderTwo : Prop :=
  ∀ (p r : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart), DominoBase p r PF PH χ χ' →
    χ.IsSourceMinimal χ.parent →
    ∀ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries,
      CanonicalStrips χ.parent χ'.parent PF PH S₁ S₂ S₃ S₄ →
      ∀ (K' : Type) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 → (2 : K') ≠ 0 →
        ∀ Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧,
          OrientedLeading ζ S₁ S₂ S₃ S₄ Z B → blueQ ζ B ≠ 2

/-- A charted pair of domino outers that is settled for a trivial reason (the parents are
translates of one another) or whose domino comparison passes the generation test
(for some strips with the unit signals, over some field with a primitive `p`-th root of unity). -/
def DominoBasePass (χ χ' : Chart) : Prop :=
  ∃ p : ℕ, ChartedPair p χ χ' ∧ IsDominoOuter χ.D ∧ IsDominoOuter χ'.D ∧
    ((∃ t, χ'.parent = translate t χ.parent) ∨
      ∃ (r : ℕ) (PF PH : Profile (r + 1)), cellProfile χ.parent = ⟨r + 1, PF⟩ ∧
        cellProfile χ'.parent = ⟨r + 1, PH⟩ ∧ PF.schur = PH.schur ∧
        ∃ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries,
          CanonicalStrips χ.parent χ'.parent PF PH S₁ S₂ S₃ S₄ ∧
          ∃ (K' : Type) (_ : Field K') (_ : Algebra LambdaField K') (ζ : K'),
            IsPrimitiveRoot ζ p ∧ (p : K') ≠ 0 ∧ (2 : K') ≠ 0 ∧
              DominoPass ζ (redMat S₁ S₂ S₃) (blueMat S₁ S₂ S₄))

/-- **Both colors, the test and a source minimum are contradictory** (given `lem:order-two` and
`lem:smaller`): in an orientation with both colors and the largest order in red, the arithmetic of
`lem:leading` gives `q ∣ p`, `q < p`, `lem:order-two` gives `2 < q`, the passing test and
`lem:smaller` give a proper legal chart of pitch `q`, whose score is strictly smaller. -/
theorem false_of_oriented (hO : LemOrderTwo) (hSm : LemSmaller)
    {p r : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart} (hb : DominoBase p r PF PH χ χ')
    (hmin : χ.IsSourceMinimal χ.parent) {w : ℕ} (hp2 : 2 ≤ p)
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (hA : CanonicalStrips χ.parent χ'.parent PF PH S₁ S₂ S₃ S₄)
    {K' : Type} [Field K'] [Algebra LambdaField K'] {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0) (h2 : (2 : K') ≠ 0) (hsk : SkewLawData ζ w S₁ S₂ S₃ S₄)
    (Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (hor : OrientedLeading ζ S₁ S₂ S₃ S₄ Z B)
    (hpass : (dominoTestData Z B (blueQ ζ B) (greatestReach (constMat Z) p)).Passes p) :
    False := by
  have hq2 := hO p r PF PH χ χ' hb hmin S₁ S₂ S₃ S₄ hA K' ζ hζ hpK h2 Z B hor
  obtain ⟨hcase, hboth, hmax⟩ := hor
  have : NeZero p := ⟨by omega⟩
  -- the leading data in the orientation
  have key : ∀ (T₃ T₄ : AnyStrip LambdaField p jtSeries), SkewLawData ζ w S₁ S₂ T₃ T₄ →
      Z = redMat S₁ S₂ T₃ → B = blueMat S₁ S₂ T₄ →
        1 < blueQ ζ B ∧ blueQ ζ B < p ∧ blueQ ζ B ∣ p := by
    intro T₃ T₄ hT hZ hB
    subst hZ hB
    obtain ⟨cd, h, b, hh, hb', hhne, hDr, hbne, hBr, hred, hblue, hlead⟩ :=
      leading_domino_of hp2 hζ hpK h2 hT hboth.1 hboth.2
    have hgZ := greatestReach_eq hh hhne hDr
    have hgB := greatestReach_eq hb' hbne hBr
    obtain ⟨x, hx, hxmax⟩ := hmax
    rw [hgZ] at hx hxmax
    rw [hgB] at hxmax
    have hq : blueQ ζ (blueMat S₁ S₂ T₄) = blueOrder cd := by
      unfold blueQ blueOrder
      rw [hgB, hblue]
    rw [hq]
    obtain ⟨h1, h3, h4, h5, -⟩ := hlead (addOrderOf x)
      ⟨x, hred ▸ hx, rfl, fun y hy => hxmax y (by rwa [hred, hblue] at hy)⟩
    exact ⟨h1, lt_of_lt_of_le h3 (Nat.le_of_dvd (by omega) h5), h4.trans h5⟩
  have hqs : 1 < blueQ ζ B ∧ blueQ ζ B < p ∧ blueQ ζ B ∣ p := by
    rcases hcase with ⟨hZ, hB⟩ | ⟨hZ, hB⟩
    · exact key S₃ S₄ hsk hZ hB
    · exact key S₄ S₃ hsk.swap hZ hB
  obtain ⟨hq1, hqp, hqd⟩ := hqs
  have hq3 : 2 < blueQ ζ B := by omega
  obtain ⟨χ'', hχ'', hch''⟩ := hSm p r PF PH χ χ' hb hmin S₁ S₂ S₃ S₄ hA K' ζ hζ hpK h2 Z B
    ⟨hcase, hboth, hmax⟩ hpass hq3
  have hchF : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hs1 : χ.score = score (span χ.parent) p := hb.pair.1.score_eq hchF
  have hs2 : χ''.score = score (span χ.parent) (blueQ ζ B) := hχ''.score_eq hch''
  have hle := hmin.2.2 χ'' hχ''.1 hch''
  have hlt := score_lt_of_dvd (N := span χ.parent) hqd hqp
  rw [hs1, hs2] at hle
  exact absurd hle (not_le.mpr hlt)

/-- **Conditional collective generation at a domino base.**  For a source-minimal chart, a domino base that passes
the generation test has a settled inner comparison: if one color is empty `lem:register`
applies; two nonempty colors with the test passing contradict source minimality
(`false_of_oriented`). -/
theorem innerSettled_of_dominoBasePass (hThm : ThmPitch) (hO : LemOrderTwo) (hSm : LemSmaller)
    {χ χ' : Chart} (hmin : χ.IsSourceMinimal χ.parent) (h : DominoBasePass χ χ') :
    SkewRestorationClock.InnerSettled χ χ' := by
  obtain ⟨p, hpair, hD, hD', hcase⟩ := h
  obtain ⟨hχ, hχ', hs⟩ := hpair
  obtain ⟨w, hp2, hw, hNF, hNH, hwid, hwid'⟩ := domino_numerics hχ hχ' hs hD hD'
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hHc := hχ'.1.isConnectedSkew_parent_of hch'
  have hVF := varies_le_two hThm hχ
  have hVH := varies_le_two hThm hχ'
  rcases hcase with ⟨t, ht⟩ | ⟨r, PF, PH, hcF, hcH, hS, S₁, S₂, S₃, S₄, hA, K', _, _, ζ, hζ, hpK,
    h2, hpass⟩
  · exact innerSettled_of_translate hFc hHc hχ.1 hχ'.1 hch hch' hχ.2 hχ'.2 hwid hwid' hp2 hw hNF
      hNH ht
  · have hsk := lem_skew_domino_of hFc hHc hp2 hw hNF hNH hVF hVH hcF hcH hS hA.1 K' ζ hζ hpK
    have hbase : DominoBase p r PF PH χ χ' := ⟨⟨hχ, hχ', hs⟩, hD, hD', hcF, hcH, hS⟩
    have hp0 : 0 < p := by omega
    have hempty : UpperEmpty (redMat S₁ S₂ S₃) (blueMat S₁ S₂ S₄) →
        SkewRestorationClock.InnerSettled χ χ' := by
      rintro (hz | hb)
      · exact lem_register_forward_of hFc hHc hp2 hw hNF hNH hVF hVH hcF hcH hS hχ.1 hχ'.1 hch hch'
          hχ.2 hχ'.2 hwid hwid' S₁ S₂ S₃ S₄ hA.1.1 hζ hpK (redEmpty_of_levels_zero hp0 hζ hpK hz)
      · exact lem_register_forward_blue_of hFc hHc hp2 hw hNF hNH hVF hVH hcF hcH hS hχ.1 hχ'.1 hch
          hch' hχ.2 hχ'.2 hwid hwid' S₁ S₂ S₃ S₄ hA.1.1 hζ hpK
          (blueEmpty_of_levels_zero hp0 hζ hpK hb)
    -- the passing orientation
    have horiented : ∀ Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧,
        ((Z = redMat S₁ S₂ S₃ ∧ B = blueMat S₁ S₂ S₄) ∨
          (Z = blueMat S₁ S₂ S₄ ∧ B = redMat S₁ S₂ S₃)) → OrientedPass ζ Z B →
        SkewRestorationClock.InnerSettled χ χ' := by
      intro Z B hcase' ⟨hmax, hpasses⟩
      by_cases hboth : BothLevels Z B
      · exact (false_of_oriented hO hSm hbase hmin hp2 hA hζ hpK h2 hsk Z B ⟨hcase', hboth, hmax⟩
          hpasses).elim
      · have hue : UpperEmpty Z B := by
          unfold BothLevels at hboth
          rw [not_and_or] at hboth
          exact hboth
        rcases hcase' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hempty hue
        · exact hempty hue.symm
    rcases hpass with hue | ho | ho
    · exact hempty hue
    · exact horiented _ _ (Or.inl ⟨rfl, rfl⟩) ho
    · exact horiented _ _ (Or.inr ⟨rfl, rfl⟩) ho

end SkewRestorationClock.Domino
