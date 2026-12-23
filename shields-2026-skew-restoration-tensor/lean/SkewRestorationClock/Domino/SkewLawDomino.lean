/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SkewLawDomino.lean (neutral strip)
import SkewRestorationClock.Domino.SkewLaw
import SkewRestorationClock.Domino.StripMixed

/-!
# The skew law for two Schur-equal domino charts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals», `eq:skew`).

For two connected skew diagrams `F`, `H` of span `2p + w` with at most two varying slots and
Schur-equal cell profiles, `lem_skew_domino` gives four strips (the strips of
`lem_period_sum_domino`) such that, over every field `K'` containing the letters with a primitive
`p`-th root of unity `ζ`, the transformed differences `D = P₁ - P₃`, `B = P₁ - P₄` satisfy
`eq:skew`: the weighted symmetrized entries are `O(s^{p+1})`.  The same strips satisfy the
mixed identity modulo `t²` (`mixed_mod`), whence `eq:columns` to order `2` and, when `2 ≠ 0` in
`K'`, `eq:disjoint`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

universe u

theorem lem_skew_domino {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur) :
    ∃ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries,
      ∀ (K' : Type u) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 →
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
                cycProj S₄.L jtSeries S₄.û) a b) i j)) := by
  obtain ⟨S₁, h1, hL1⟩ := anyStrip_exists hF hp hw hNF hVF
  obtain ⟨S₂, h2, hL2⟩ := turnedStrip_exists hF hp hw hNF hVF
  obtain ⟨S₃, h3, hL3⟩ := anyStrip_exists hH hp hw hNH hVH
  obtain ⟨S₄, h4, hL4⟩ := turnedStrip_exists hH hp hw hNH hVH
  rw [hcF] at h1 h2
  rw [hcH] at h3 h4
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
  refine ⟨S₁, S₂, S₃, S₄, fun K' _ _ ζ hζ hpK => ?_⟩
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
