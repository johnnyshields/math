/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Classification.Count

/-!
# `ex:two-corners`

For `L = (2, 1)` the four diagrams obtained from `L ∘_∅ L` by the two choices of orientation are
distinct and have one skew Schur function, and `L` has no proper chart.  That they exhaust their
class follows from `thm:connected`(ii).
-/

namespace SkewExistenceAyb.Classification

open SkewGluing

/-- `L = (2, 1)`. -/
def cornerL : Diagram := skewOf [2, 1] []

/-- The empty mark on `L`. -/
def cornerMark : MarkedInner := ⟨cornerL, ∅, vH cornerL, .a⟩

theorem isConnectedSkew_cornerL : IsConnectedSkew cornerL := by decide +kernel

theorem isLegal_cornerMark : cornerMark.IsLegal := by decide +kernel

theorem not_hasProperChart_cornerL : ¬ HasProperChart cornerL := by
  rintro ⟨χ, hχ, t, ht⟩
  have h := hχ.four_le_span_parent
  have hs : span cornerL = 3 := by decide +kernel
  rw [ht, span_translate] at hs
  omega

theorem not_isSelfTurned_cornerL : ¬ IsSelfTurned cornerL := by
  intro h
  have h' := (normalize_eq_iff isConnectedSkew_cornerL.2.1).mpr h
  revert h'
  decide +kernel

/-- The four composites are pairwise distinct up to translation. -/
theorem corners_distinct :
    [normalize (cornerMark.compose cornerL), normalize (cornerMark.rotate.compose cornerL),
      normalize (cornerMark.compose (rotate cornerL)),
      normalize (cornerMark.rotate.compose (rotate cornerL))].Nodup := by
  decide +kernel

/-- The four composites have one skew Schur function. -/
theorem corners_cellSchur (D : Diagram) (hD : D = cornerL ∨ D = rotate cornerL)
    (ω : MarkedInner) (hω : ω = cornerMark ∨ ω = cornerMark.rotate) :
    cellSchur (ω.compose D) = cellSchur (cornerMark.compose cornerL) := by
  have h : (⟨cornerL, [cornerMark]⟩ : Presentation).Related ⟨D, [ω]⟩ :=
    ⟨hD, .cons hω .nil⟩
  have hL : (⟨cornerL, [cornerMark]⟩ : Presentation).IsLegal :=
    ⟨isConnectedSkew_cornerL, by simpa using isLegal_cornerMark⟩
  exact (h.cellSchur_diagram_eq hL).symm

/-- `L ∘_∅ L` with the factor `L` is an irreducible factorization. -/
theorem isIrreducibleFactorization_corners :
    IsIrreducibleFactorization cornerL [cornerMark] := by
  refine .step [] cornerMark (.first isConnectedSkew_cornerL not_hasProperChart_cornerL)
    ⟨⟨isConnectedSkew_cornerL, by decide +kernel, by decide +kernel, isLegal_cornerMark⟩,
      IsTranslate.refl _, fun χ hχ hch => ?_⟩
  obtain ⟨hD, hc, hcE, hω⟩ := hχ
  obtain ⟨t, ht⟩ := hch
  have h9 : span (cornerMark.compose cornerL) = 9 := by decide +kernel
  have hspan : (span χ.parent : ℤ) = span χ.D * χ.ω.period + χ.ω.width :=
    MarkedInner.span_compose hD hω
  have h9' : span χ.parent = 9 := by
    have := congrArg span ht
    rw [span_translate, product_nil, h9] at this
    exact this.symm
  have hE := hω.1.span_eq
  have hn : 0 ≤ (χ.ω.width : ℤ) ∧ (χ.ω.width : ℤ) < χ.ω.period := hω.2.2.1
  have hN : 2 ≤ span χ.ω.E := two_le_span_of_two_le_card hω.1.1 hcE
  have h0 : chartScore ⟨product cornerL [], cornerMark⟩ = toLex (0, 3) := by
    unfold chartScore
    have h1 : cornerMark.width = 0 := by decide +kernel
    have h2 : span cornerMark.E = 3 := by decide +kernel
    rw [h1, h2]
  rw [h0]
  unfold chartScore
  rw [Prod.Lex.toLex_le_toLex]
  dsimp only
  rcases Nat.eq_zero_or_pos χ.ω.width with hw | hw
  · refine Or.inr ⟨hw.symm, ?_⟩
    by_contra h
    have h2 : span χ.ω.E = 2 := by omega
    have hq : χ.ω.period = 2 := by omega
    rw [h9', hq, hw] at hspan
    omega
  · exact Or.inl hw

/-- The class of `L ∘_∅ L` has exactly four members, given `thm:first-mark` and the tensor
corollary. -/
theorem ncard_corners (hFM : FirstMarkStatement) (hfree : MinimalChartDivisorFreeStatement)
    (hcount : FiberCountStatement) :
    (normalizedSchurClass (cornerMark.compose cornerL)).ncard = 4 := by
  classical
  have h := ncard_product hFM hfree hcount isIrreducibleFactorization_corners
  have hr : (⟨cornerL, [cornerMark]⟩ : Presentation).asymmetryCount = 2 := by
    rw [show [cornerMark] = [] ++ [cornerMark] from rfl, asymmetryCount_snoc,
      asymmetryCount_nil, ite_eq_right not_isSelfTurned_cornerL,
      ite_eq_right (show ¬ IsSelfTurned cornerMark.E from not_isSelfTurned_cornerL)]
  rwa [hr] at h

end SkewExistenceAyb.Classification
