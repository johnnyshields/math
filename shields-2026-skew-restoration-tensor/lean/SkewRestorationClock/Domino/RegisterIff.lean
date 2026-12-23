/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/RegisterIff.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.Register
import SkewRestorationClock.Domino.InnerProfile

/-!
# `lem:register` as an equivalence

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:register`): at least one color is empty if and only if the two actual inners
are translates or half-turns of one another.

The setting is that of two proper legal charts `χ`, `χ'` of Schur-equal connected parents `F`, `H`
of span `2p + w` and the same pitch `p` and width `w`, with at most two varying labeled residues
and a domino outer for `χ`.  The four strips are the source strip, its turn, the mate strip and
its turn; the red color is empty when every entry of the transformed difference `P₁ - P₃` has
order at least `1`, the blue color when the same holds for `P₁ - P₄` (`RedEmpty`, `BlueEmpty`).

* `lem_register_forward_of`, `lem_register_forward_blue_of`: for all strips with the unit
  signals of the source and of the mate, over every field `K'` with a primitive `p`-th root of
  unity, an empty color gives `InnerSettled χ χ'`.
* `lem_register_converse`: a settled inner comparison gives strips with the unit signals for
  which one color is empty over every field.
* `lem_register`: the two together.
* `lem_register_iff`: the equivalence between `InnerSettled χ χ'` and the existence of strips
  with an empty color over every field with a primitive `p`-th root of unity.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

universe u

/-- The red color of the strips `S₁`, `S₃` is empty: every entry of the transformed difference
`P₁ - P₃` has order at least `1`. -/
def RedEmpty {K' : Type*} [Field K'] [Algebra LambdaField K'] {p : ℕ} (ζ : K')
    (S₁ S₃ : AnyStrip LambdaField p jtSeries) : Prop :=
  ∀ i j : Fin p, OrdGe 1 (tSeries p ζ (fun a b =>
    (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û) a b) i j)

/-- The blue color of the strips `S₁`, `S₄` is empty: every entry of the transformed difference
`P₁ - P₄` has order at least `1`. -/
def BlueEmpty {K' : Type*} [Field K'] [Algebra LambdaField K'] {p : ℕ} (ζ : K')
    (S₁ S₄ : AnyStrip LambdaField p jtSeries) : Prop :=
  RedEmpty ζ S₁ S₄

/-- The unit signals of the four strips: the source strip, its turn, the mate strip and its
turn. -/
def StripUnits {r p : ℕ} (PF PH : Profile (r + 1))
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) : Prop :=
  S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
  S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
  S₃.U = unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries ∧
  S₄.U = unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries

/-- **`lem:register`, forward direction, red color (all strips).**  Let `χ`, `χ'` be proper legal
charts of Schur-equal connected parents `F`, `H` of span `2p + w`, pitch `p` and width `w`.  For
strips with the unit signals of the source and the mate, over every field `K'` with a primitive
`p`-th root of unity, if the red color is empty the inner of `χ'` is a translate of the inner of
`χ`. -/
theorem lem_register_forward_of {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hch : χ.IsChartOf F)
    (hch' : χ'.IsChartOf H) (hper : χ.period = p) (hper' : χ'.period = p)
    (hwid : χ.ω.width = w) (hwid' : χ'.ω.width = w)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) (hU : StripUnits PF PH S₁ S₂ S₃ S₄)
    {K' : Type u} [Field K'] [Algebra LambdaField K'] {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0) (hred : RedEmpty ζ S₁ S₃) :
    SkewRestorationClock.InnerSettled χ χ' := by
  obtain ⟨W1, W2⟩ := register_forward_words_of hF hH hp hw hNF hNH hVF hVH hcF hcH hS S₁ S₂ S₃ S₄
    hU.1 hU.2.1 hU.2.2.1 hU.2.2.2 hζ hpK hred
  obtain ⟨v, hv⟩ := inner_translate_of_words hF hH hχ hχ' hch hch' hper hper' hwid hwid' hp hw
    hNF hNH W1 W2
  exact ⟨v, Or.inl hv⟩

/-- **`lem:register`, forward direction, blue color (all strips).**  The same conclusion when the
blue color is empty: the inner of `χ'` is a translate of the half-turn of the inner of `χ`. -/
theorem lem_register_forward_blue_of {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hch : χ.IsChartOf F)
    (hch' : χ'.IsChartOf H) (hper : χ.period = p) (hper' : χ'.period = p)
    (hwid : χ.ω.width = w) (hwid' : χ'.ω.width = w)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) (hU : StripUnits PF PH S₁ S₂ S₃ S₄)
    {K' : Type u} [Field K'] [Algebra LambdaField K'] {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0) (hblue : BlueEmpty ζ S₁ S₄) :
    SkewRestorationClock.InnerSettled χ χ' := by
  obtain ⟨W1, W2⟩ := register_forward_words_blue_of hF hH hp hw hNF hNH hVF hVH hcF hcH hS
    S₁ S₂ S₃ S₄ hU.1 hU.2.1 hU.2.2.1 hU.2.2.2 hζ hpK hblue
  have hNrH : span (rotate H) = 2 * p + w := by rw [span_rotate]; exact hNH
  obtain ⟨v, hv⟩ := inner_translate_of_words hF (isConnectedSkew_rotate hH) hχ hχ'.rotate hch
    (SkewGluing.TwoRoots.chart_rotate hχ' hch') hper hper' hwid
    ((MarkedInner.width_rotate χ'.ω).trans hwid') hp hw hNF hNrH W1 W2
  have hv' : rotate (rotate χ'.ω.E) = rotate (translate v χ.ω.E) := congrArg rotate hv
  rw [SkewGluing.rotate_rotate, rotate_translate_eq] at hv'
  exact ⟨-v, Or.inr hv'⟩

/-- **`lem:register`, converse.**  If the inner comparison is settled and `χ` has a domino outer,
there are strips with the unit signals of the source and the mate for which, over every field
`K'`, the red or the blue color is empty. -/
theorem lem_register_converse {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hp : 2 ≤ p) (hw : w < p) (hNF : span F = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur)
    {χ χ' : Chart} (hχ : IsProperLegalOfPitch χ p) (hχ' : IsProperLegalOfPitch χ' p)
    (hch : χ.IsChartOf F) (hch' : χ'.IsChartOf H) (hD : IsDominoOuter χ.D)
    (hset : SkewRestorationClock.InnerSettled χ χ') :
    ∃ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries, StripUnits PF PH S₁ S₂ S₃ S₄ ∧
      ∀ (K' : Type u) [Field K'] [Algebra LambdaField K'] (ζ : K'),
        RedEmpty ζ S₁ S₃ ∨ BlueEmpty ζ S₁ S₄ := by
  have hs : cellSchur H = cellSchur F := by
    have hHc := hχ'.1.isConnectedSkew_parent_of hch'
    rw [cellSchur_of_isConnectedSkew hHc, cellSchur_of_isConnectedSkew hF, hcF, hcH]
    exact hS.symm
  rcases cellProfile_of_innerSettled hχ hχ' hch hch' hs hD hset with hc | hc
  · obtain ⟨S₁, S₂, S₃, S₄, h1, h2, h3, h4, h⟩ :=
      register_converse_translate hF hp hw hNF hVF hcF hcH hc
    exact ⟨S₁, S₂, S₃, S₄, ⟨h1, h2, h3, h4⟩, fun K' _ _ ζ => Or.inl (fun i j => h K' ζ i j)⟩
  · obtain ⟨S₁, S₂, S₃, S₄, h1, h2, h3, h4, h⟩ :=
      register_converse_rotate hF hp hw hNF hVF hcF hcH hc
    exact ⟨S₁, S₂, S₃, S₄, ⟨h1, h2, h3, h4⟩, fun K' _ _ ζ => Or.inr (fun i j => h K' ζ i j)⟩

/-- The setting of `lem:register` and its two directions, together: for every strips with the unit
signals and every field `K'` with a primitive `p`-th root of unity, an empty color settles the
inner comparison; and a settled inner comparison gives strips for which a color is empty over
every field. -/
theorem lem_register {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur)
    {χ χ' : Chart} (hχ : IsProperLegalOfPitch χ p) (hχ' : IsProperLegalOfPitch χ' p)
    (hch : χ.IsChartOf F) (hch' : χ'.IsChartOf H) (hwid : χ.ω.width = w)
    (hwid' : χ'.ω.width = w) (hD : IsDominoOuter χ.D) :
    (∀ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries, StripUnits PF PH S₁ S₂ S₃ S₄ →
      ∀ (K' : Type u) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 → (RedEmpty ζ S₁ S₃ ∨ BlueEmpty ζ S₁ S₄) →
          SkewRestorationClock.InnerSettled χ χ') ∧
    (SkewRestorationClock.InnerSettled χ χ' →
      ∃ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries, StripUnits PF PH S₁ S₂ S₃ S₄ ∧
        ∀ (K' : Type u) [Field K'] [Algebra LambdaField K'] (ζ : K'),
          RedEmpty ζ S₁ S₃ ∨ BlueEmpty ζ S₁ S₄) := by
  refine ⟨fun S₁ S₂ S₃ S₄ hU K' _ _ ζ hζ hpK h => ?_, fun hset =>
    lem_register_converse hF hp hw hNF hVF hcF hcH hS hχ hχ' hch hch' hD hset⟩
  rcases h with h | h
  · exact lem_register_forward_of hF hH hp hw hNF hNH hVF hVH hcF hcH hS hχ.1 hχ'.1 hch hch'
      hχ.2 hχ'.2 hwid hwid' S₁ S₂ S₃ S₄ hU hζ hpK h
  · exact lem_register_forward_blue_of hF hH hp hw hNF hNH hVF hVH hcF hcH hS hχ.1 hχ'.1 hch hch'
      hχ.2 hχ'.2 hwid hwid' S₁ S₂ S₃ S₄ hU hζ hpK h

/-- **`lem:register`.**  At least one color is empty if and only if the two actual inners are
translates or half-turns of one another: the inner comparison `InnerSettled χ χ'` holds exactly
when there are strips with the unit signals of the source and of the mate for which, over every
field `K'` with a primitive `p`-th root of unity, the red color (`P₁ - P₃`) or the blue color
(`P₁ - P₄`) is empty. -/
theorem lem_register_iff {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur)
    {χ χ' : Chart} (hχ : IsProperLegalOfPitch χ p) (hχ' : IsProperLegalOfPitch χ' p)
    (hch : χ.IsChartOf F) (hch' : χ'.IsChartOf H) (hwid : χ.ω.width = w)
    (hwid' : χ'.ω.width = w) (hD : IsDominoOuter χ.D) :
    SkewRestorationClock.InnerSettled χ χ' ↔
      ∃ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries, StripUnits PF PH S₁ S₂ S₃ S₄ ∧
        ∀ (K' : Type) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
          (p : K') ≠ 0 → (RedEmpty ζ S₁ S₃ ∨ BlueEmpty ζ S₁ S₄) := by
  obtain ⟨hfwd, hconv⟩ := lem_register hF hH hp hw hNF hNH hVF hVH hcF hcH hS hχ hχ' hch hch'
    hwid hwid' hD
  constructor
  · intro hset
    obtain ⟨S₁, S₂, S₃, S₄, hU, h⟩ := hconv hset
    exact ⟨S₁, S₂, S₃, S₄, hU, fun K' _ _ ζ _ _ => h K' ζ⟩
  · rintro ⟨S₁, S₂, S₃, S₄, hU, h⟩
    have hp0 : NeZero p := ⟨by omega⟩
    have hK : NeZero (p : AlgebraicClosure LambdaField) := ⟨by
      exact_mod_cast hp0.out⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure LambdaField) p
    exact hfwd S₁ S₂ S₃ S₄ hU (AlgebraicClosure LambdaField) ζ hζ hK.out
      (h (AlgebraicClosure LambdaField) ζ hζ hK.out)

end SkewRestorationClock.Domino
