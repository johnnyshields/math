/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/StripFamily.lean (restored clock version)
import SkewRestorationClock.Domino.SkewLawDomino
import SkewRestorationClock.Domino.TurnedStrip
import SkewRestorationClock.Domino.RegisterIff

/-!
# The skew law for given strips

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals», `eq:skew`, `eq:columns`, `eq:disjoint`).

`lem_skew_domino` is stated for strips supplied by an existence theorem.  `lem_skew_domino_of`
states the same four assertions (`SkewLawData`: `eq:skew`, the diagonal, `eq:columns` modulo `s²`
and `eq:disjoint`) for every strips with the unit signals of the source and the mate
(`StripUnits`) and the padded-inverse description of their matrices, so that the colors of the same
strips can be compared with the inner comparison of `lem:register`.  `exists_actualStrips` supplies
such strips.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

universe u

/-- The four assertions of the skew law of two Schur-equal domino charts for the strips
`S₁, …, S₄` over a field `K'` with the primitive `p`-th root `ζ`: `eq:skew` for the transformed
differences `P₁ - P₃`, `P₁ - P₄`, the diagonal, `eq:columns` modulo `s²`, and (when `2 ≠ 0`)
`eq:disjoint`. -/
def SkewLawData {K' : Type*} [Field K'] [Algebra LambdaField K'] {p : ℕ} (ζ : K') (w : ℕ)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) : Prop :=
        (∀ i j : Fin p,
          OrdGe ((p : ℤ) + 1)
              (lam K' ζ w (jtSeries * (S₁.û * S₂.û)) i *
                  tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                    cycProj S₃.L jtSeries S₃.û) a b) i j +
                lam K' ζ w (jtSeries * (S₁.û * S₂.û)) j *
                  tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                    cycProj S₃.L jtSeries S₃.û) a b) j i) ∧
            OrdGe ((p : ℤ) + 1)
              (lam K' ζ w (jtSeries * (S₁.û * S₂.û)) i *
                  tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                    cycProj S₄.L jtSeries S₄.û) a b) i j +
                lam K' ζ w (jtSeries * (S₁.û * S₂.û)) j *
                  tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                    cycProj S₄.L jtSeries S₄.û) a b) j i)) ∧
        ((2 : K') ≠ 0 → ∀ i : Fin p,
          OrdGe ((p : ℤ) + 1) (tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
              cycProj S₃.L jtSeries S₃.û) a b) i i) ∧
            OrdGe ((p : ℤ) + 1) (tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
              cycProj S₄.L jtSeries S₄.û) a b) i i)) ∧
        (∀ i j k : Fin p,
          OrdGe 2 (tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                cycProj S₃.L jtSeries S₃.û) a b) i j *
              tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                cycProj S₄.L jtSeries S₄.û) a b) i k +
            tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                cycProj S₃.L jtSeries S₃.û) a b) i k *
              tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                cycProj S₄.L jtSeries S₄.û) a b) i j -
            (tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                cycProj S₃.L jtSeries S₃.û) a b) i j *
              tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                cycProj S₄.L jtSeries S₄.û) a b) j k +
            tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                cycProj S₃.L jtSeries S₃.û) a b) i k *
              tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                cycProj S₄.L jtSeries S₄.û) a b) k j +
            tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                cycProj S₄.L jtSeries S₄.û) a b) i j *
              tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                cycProj S₃.L jtSeries S₃.û) a b) j k +
            tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                cycProj S₄.L jtSeries S₄.û) a b) i k *
              tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                cycProj S₃.L jtSeries S₃.û) a b) k j))) ∧
        ((2 : K') ≠ 0 → ∀ i j : Fin p,
          OrdGe 2 (tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                cycProj S₃.L jtSeries S₃.û) a b) i j *
              tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
                cycProj S₄.L jtSeries S₄.û) a b) i j))

/-- The unit signals and the padded-inverse description of four strips of two diagrams: the strips
of `F`, of its half-turn, of `H` and of its half-turn. -/
def ActualStrips {r p : ℕ} (F H : Diagram) (PF PH : Profile (r + 1))
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) : Prop :=
  StripUnits PF PH S₁ S₂ S₃ S₄ ∧
    IsPaddedInverse (phaseMat p jtSeries) S₁.L (neutralC (cellProfile F).2 p)
      (neutralI (cellProfile F).2 p) ∧
    IsPaddedInverse (phaseMat p jtSeries) S₂.L (neutralC (cellProfile (rotate F)).2 p)
      (neutralI (cellProfile (rotate F)).2 p) ∧
    IsPaddedInverse (phaseMat p jtSeries) S₃.L (neutralC (cellProfile H).2 p)
      (neutralI (cellProfile H).2 p) ∧
    IsPaddedInverse (phaseMat p jtSeries) S₄.L (neutralC (cellProfile (rotate H)).2 p)
      (neutralI (cellProfile (rotate H)).2 p)

/-- Strips of the two diagrams with the unit signals and the padded-inverse description exist. -/
theorem exists_actualStrips {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) :
    ∃ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries, ActualStrips F H PF PH S₁ S₂ S₃ S₄ := by
  obtain ⟨S₁, h1, hL1⟩ := anyStrip_exists hF hp hw hNF hVF
  obtain ⟨S₂, h2, hL2⟩ := turnedStrip_exists hF hp hw hNF hVF
  obtain ⟨S₃, h3, hL3⟩ := anyStrip_exists hH hp hw hNH hVH
  obtain ⟨S₄, h4, hL4⟩ := turnedStrip_exists hH hp hw hNH hVH
  rw [hcF] at h1 h2
  rw [hcH] at h3 h4
  exact ⟨S₁, S₂, S₃, S₄, ⟨h1, h2, h3, h4⟩, hL1, hL2, hL3, hL4⟩

/-- **The skew law, for given strips.**  For strips with the unit signals of the two diagrams and
their padded-inverse descriptions, over every field `K'` with a primitive `p`-th root of unity,
`SkewLawData` holds: `eq:skew`, the diagonal, `eq:columns` modulo `s²` and `eq:disjoint`. -/
theorem lem_skew_domino_of {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (_hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur)
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries} (hA : ActualStrips F H PF PH S₁ S₂ S₃ S₄) :
    ∀ (K' : Type u) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
      (p : K') ≠ 0 → SkewLawData ζ w S₁ S₂ S₃ S₄ := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hL1, hL2, hL3, hL4⟩ := hA
  have hspF := span_cellProfile hF
  rw [hcF] at hspF
  obtain ⟨hm, -⟩ := hW_of_schur_eq PF PH hS
  have hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries :=
    ⟨hm, h1, h2, by rw [h3]; exact (unitU_cast hm jtSeries _).symm,
      by rw [h4]; exact (unitU_antiT_cast hm jtSeries _).symm⟩
  have hHc : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
  have hW1 : constantCoeff (jtSeries * (S₁.û * S₂.û)) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero hHc (mul_ne_zero (S₁.û_const_ne (by omega)) (S₂.û_const_ne (by omega)))
  intro K' _ _ ζ hζ hpK
  have hsk := fun i j => eq_skew PF PH hS (by omega) (by simp only at hspF; omega) S₁ S₂ S₃ S₄
    hU hζ hpK hw
    (turnedStrip_L_eq_dag hF hp hw hNF hVF hL1 hL2 _ (subP_ne_zero_X (by omega)))
    (turnedStrip_L_eq_dag hH hp hw hNH hVH hL3 hL4 _ (subP_ne_zero_X (by omega))) i j
  have hΔ : Dvd2 ((cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
      (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û)) :=
    fun a i => defect_entries_dvd PF PH hS (by omega) (by simp only at hspF; omega)
      S₁ S₂ S₃ S₄ hU a i
  have hM : ∀ x y : LambdaField⟦X⟧, ∀ n, n < 2 * p →
      coeff n (mixErrA (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û)
        (cycProj S₁.L jtSeries S₁.û - cycProj S₄.L jtSeries S₄.û) x y) = 0 :=
    fun x y n hn => mixed_mod (by omega) _ _ _ _ hΔ
      (fun f => strip_motSum_dvd2 PF PH hS (by omega) (by simp only at hspF; omega)
        S₁ S₂ S₃ S₄ hU f) x y hn
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hdiag : (2 : K') ≠ 0 → ∀ i : Fin p,
      OrdGe ((p : ℤ) + 1) (tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
          cycProj S₃.L jtSeries S₃.û) a b) i i) ∧
        OrdGe ((p : ℤ) + 1) (tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
          cycProj S₄.L jtSeries S₄.û) a b) i i) := fun h2 i =>
    ⟨diag_of_skew hζ0 w hW1 h2 i (by simpa using (hsk i i).1),
      diag_of_skew hζ0 w hW1 h2 i (by simpa using (hsk i i).2)⟩
  refine ⟨hsk, hdiag, fun i j k => ?_, fun h2 i j => ?_⟩
  · exact columns_of_mixed_mod (by omega) hζ hpK _ _ hM i j k
  · exact disjoint_of_mixed_mod (by omega) hζ hpK h2 _ _ hM (fun j => (hdiag h2 j).1)
      (fun j => (hdiag h2 j).2) i j

end SkewRestorationClock.Domino
