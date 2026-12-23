/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2DominoMinimumStatement.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.DominoMinimumFinal
import SkewRestorationClock.Domino.RegisterIff
import SkewRestorationClock.Domino.CollectiveDefs

/-!
# `prop:domino-minimum` as "at least one color is empty"

Formalizes `shields-2026-skew-restoration-clock.tex`, `prop:domino-minimum`: for two proper legal
charts of the same pitch with domino outers and equal skew Schur functions, the first
source-minimal, at least one color is empty.

`PropDominoMinimumStatement` states this in the vocabulary of `lem:register`: for the canonical
strips of the two parents and every field with a primitive `p`-th root of unity, the red color
(`P₁ - P₃`) or the blue color (`P₁ - P₄`) is empty (`RedEmpty`, `BlueEmpty`: every transformed
entry has order at least `1`).  `PropDominoMinimum` is the leading-level form that the appendices
prove: no orientation has both leading levels nonzero with the largest order in red.

* `levels_zero_of_redEmpty`: an empty color has every level polynomial zero (a nonzero level
  polynomial of degree `< p` does not vanish at all `p`-th roots of unity).
* `exists_oriented_maxInRed`: with both leading levels nonzero, one of the two assignments of the
  colors to `Z`, `B` has the largest order in `Z`.
* `propDominoMinimum_iff`: `PropDominoMinimum ↔ PropDominoMinimumStatement`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

section roots

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {p : ℕ} {ζ : K'}

/-- A level polynomial vanishing at all `p`-th roots of unity is zero. -/
theorem levelPoly_eq_zero_of_aeval (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p) (D0 : ℕ → ℕ → K)
    {a : ℕ} (h : ∀ u < p, Polynomial.aeval (ζ ^ u) (levelPoly D0 p a) = 0) :
    levelPoly D0 p a = 0 := by
  have hdeg := natDegree_levelPoly_le D0 p a
  have hm : (levelPoly D0 p a).map (algebraMap K K') = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun u : Fin p => ζ ^ (u : ℕ)) ?_ ?_ ?_
    · intro u v huv
      exact Fin.ext (hζ.pow_inj u.2 v.2 huv)
    · intro u
      rw [Polynomial.eval_map_algebraMap]
      exact h u u.2
    · rw [Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.natDegree_map_le (by omega)
  exact Polynomial.map_injective _ (algebraMap K K').injective
    (by rw [hm, Polynomial.map_zero])

/-- Order at least `1` of the transformed entries in the column `0` gives vanishing levels. -/
theorem levels_zero_of_ordGe (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0)
    (M : Matrix (Fin p) (Fin p) K⟦X⟧)
    (h : ∀ i j : Fin p, OrdGe 1 (tSeries p ζ (fun a b => M a b) i j)) :
    ¬ ∃ a < p, levelPoly (constMat M) p a ≠ 0 := by
  rintro ⟨a, ha, hne⟩
  refine hne (levelPoly_eq_zero_of_aeval (K' := K') hp hζ _ fun u hu => ?_)
  have h1 := h ⟨u, hu⟩ ⟨0, hp⟩ (-(a : ℤ)) (by omega)
  rw [coeff_tSeries] at h1
  have h2 := tCoeff_zero_neg (L := K') (ζ := ζ) (fun a b => M a b) u a
  have h3 : tCoeff p ζ (fun a b => M a b) u 0 (-(a : ℤ)) = 0 := h1
  rw [h2] at h3
  have hp0 : ((p : K')⁻¹) ≠ 0 := inv_ne_zero hpK
  exact (mul_eq_zero.mp h3).resolve_left hp0

/-- The Fourier support of the greatest nonzero level is nonempty. -/
theorem levelSupport_greatest_nonempty (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p) (D0 : ℕ → ℕ → K)
    (hne : ∃ a < p, levelPoly D0 p a ≠ 0) :
    (levelSupport ζ D0 p (greatestReach D0 p)).Nonempty := by
  classical
  obtain ⟨a, ha, hne⟩ := hne
  have hg : levelPoly D0 p (greatestReach D0 p) ≠ 0 := by
    unfold greatestReach
    exact Nat.findGreatest_spec (P := fun a => levelPoly D0 p a ≠ 0) (m := a) (by omega) hne
  by_contra hempty
  apply hg
  have : NeZero p := ⟨hp.ne'⟩
  refine levelPoly_eq_zero_of_aeval (K' := K') hp hζ _ fun u hu => ?_
  by_contra hu0
  exact hempty ⟨(u : ZMod p), by
    simpa [levelSupport, ZMod.val_natCast_of_lt hu] using hu0⟩

end roots

section orientation

variable {K' : Type*} [Field K'] [Algebra LambdaField K'] {p : ℕ}

/-- With both leading levels nonzero, one of the two assignments of the colors has the largest
order of a colored frequency in `Z`. -/
theorem exists_oriented_maxInRed (hp : 0 < p) {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (hb : BothLevels Z B) :
    MaxInRed ζ Z B ∨ MaxInRed ζ B Z := by
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨xz, hxz⟩ := levelSupport_greatest_nonempty hp hζ (constMat Z) hb.1
  obtain ⟨xb, hxb⟩ := levelSupport_greatest_nonempty hp hζ (constMat B) hb.2
  obtain ⟨x, hxU, hmax⟩ := Set.exists_max_image
    (levelSupport ζ (constMat Z) p (greatestReach (constMat Z) p) ∪
      levelSupport ζ (constMat B) p (greatestReach (constMat B) p))
    (fun y : ZMod p => addOrderOf y) (Set.toFinite _) ⟨xz, Or.inl hxz⟩
  rcases hxU with hx | hx
  · exact Or.inl ⟨x, hx, hmax⟩
  · refine Or.inr ⟨x, hx, fun y hy => hmax y ?_⟩
    rwa [Set.union_comm]

/-- An empty red color has every level polynomial of `Z = (P₁ - P₃) M_{1/W}` zero. -/
theorem levels_zero_of_redEmpty (hp : 0 < p) {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0) {S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries} (h : RedEmpty ζ S₁ S₃) :
    ¬ ∃ a < p, levelPoly (constMat (redMat S₁ S₂ S₃)) p a ≠ 0 := by
  refine levels_zero_of_ordGe hp hζ hpK _ fun i j => ?_
  have h1 : tSeries p ζ (fun a b => (redMat S₁ S₂ S₃) a b) i j =
      tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û) a b) i j *
        evalAt K' ζ j (jtSeries * (S₁.û * S₂.û))⁻¹ :=
    tSeries_mul_phaseMat hp hζ hpK _ _ i j
  rw [h1]
  simpa using (h i j).mul (ordGe_evalAt ζ (j : ℕ) (jtSeries * (S₁.û * S₂.û))⁻¹)

end orientation

/-- **`prop:domino-minimum`, as stated.**  Two proper legal charts of the same pitch with domino
outers and equal skew Schur functions, the first source-minimal: for the canonical strips and every
field with a primitive `p`-th root of unity, the red color (`P₁ - P₃`) or the blue color
(`P₁ - P₄`) is empty. -/
def PropDominoMinimumStatement : Prop :=
  ∀ (p r : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart), DominoBase p r PF PH χ χ' →
    χ.IsSourceMinimal χ.parent →
    ∀ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries,
      CanonicalStrips χ.parent χ'.parent PF PH S₁ S₂ S₃ S₄ →
      ∀ (K' : Type) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 → (2 : K') ≠ 0 → RedEmpty ζ S₁ S₃ ∨ BlueEmpty ζ S₁ S₄

/-- **The leading-level form of `prop:domino-minimum` is the statement "at least one color is
empty".** -/
theorem propDominoMinimum_iff : PropDominoMinimum ↔ PropDominoMinimumStatement := by
  constructor
  · intro hP p r PF PH χ χ' hb hm S₁ S₂ S₃ S₄ hC K' _ _ ζ hζ hpK h2
    have hp : 0 < p := Nat.pos_of_ne_zero fun h => hpK (by simp [h])
    by_contra hn
    push Not at hn
    have hR : ∃ a < p, levelPoly (constMat (redMat S₁ S₂ S₃)) p a ≠ 0 := by
      by_contra h0
      exact hn.1 (redEmpty_of_levels_zero hp hζ hpK h0)
    have hBl : ∃ a < p, levelPoly (constMat (blueMat S₁ S₂ S₄)) p a ≠ 0 := by
      by_contra h0
      exact hn.2 (blueEmpty_of_levels_zero hp hζ hpK h0)
    rcases exists_oriented_maxInRed hp hζ _ _ (⟨hR, hBl⟩ : BothLevels _ _) with hmax | hmax
    · exact hP p r PF PH χ χ' hb hm S₁ S₂ S₃ S₄ hC K' ζ hζ hpK h2 _ _
        ⟨Or.inl ⟨rfl, rfl⟩, ⟨hR, hBl⟩, hmax⟩
    · exact hP p r PF PH χ χ' hb hm S₁ S₂ S₃ S₄ hC K' ζ hζ hpK h2 _ _
        ⟨Or.inr ⟨rfl, rfl⟩, ⟨hBl, hR⟩, hmax⟩
  · intro hS p r PF PH χ χ' hb hm S₁ S₂ S₃ S₄ hC K' _ _ ζ hζ hpK h2 Z B hO
    have hp : 0 < p := Nat.pos_of_ne_zero fun h => hpK (by simp [h])
    obtain ⟨hZB, hboth, -⟩ := hO
    have hcol := hS p r PF PH χ χ' hb hm S₁ S₂ S₃ S₄ hC K' ζ hζ hpK h2
    rcases hZB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hcol with h | h
      · exact levels_zero_of_redEmpty (S₂ := S₂) hp hζ hpK h hboth.1
      · exact levels_zero_of_redEmpty (S₂ := S₂) hp hζ hpK h hboth.2
    · rcases hcol with h | h
      · exact levels_zero_of_redEmpty (S₂ := S₂) hp hζ hpK h hboth.2
      · exact levels_zero_of_redEmpty (S₂ := S₂) hp hζ hpK h hboth.1

end SkewRestorationClock.Domino
