/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Classification.TwoCorners
import SkewExistenceAyb.Closeout.AsymmetryUnique

/-!
# The class of the two corners

`ex:two-corners`: the four composites of `(2, 1)` with itself are the whole class.  No
classification theorem is assumed.
-/

namespace SkewExistenceAyb.SmallRes

open SkewGluing SkewExistenceAyb.Classification SkewExistenceAyb.Closeout

/-- `ex:two-corners`: the normalized class of `L = (2, 1)` is `L` and its rotation. -/
theorem normalizedSchurClass_cornerL :
    normalizedSchurClass cornerL = {normalize cornerL, normalize (rotate cornerL)} := by
  have hrot : rotate cornerL = translate (-1, -1) (skewOf [2, 2] [1]) := by
    unfold cornerL
    decide +kernel
  have hschur : cellSchur cornerL = MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 3 :=
    cellSchur_hook
  have mem : ∀ D : Diagram, IsConnectedSkew D → cellSchur D = cellSchur cornerL →
      normalize D ∈ normalizedSchurClass cornerL := fun D hD h => by
    have hn : (normalize D) = translate (-(sw D)) D := rfl
    have hc : IsConnectedSkew (normalize D) := by
      change IsConnectedSkew (translate (-(sw D)) D)
      exact isConnectedSkew_translate _ hD
    refine ⟨hc, ?_, sw_normalize hD.2.1⟩
    rw [hn, cellSchur_translate, h]
  ext G
  constructor
  · rintro ⟨hG, hs, hsw⟩
    have hG0 : normalize G = G := by
      change translate (-(sw G)) G = G
      rw [hsw, neg_zero]
      simp [SkewGluing.translate]
    rw [hschur] at hs
    rcases (cellSchur_eq_hook_iff hG.1).1 hs with ⟨v, hv⟩ | ⟨v, hv⟩
    · refine Or.inl ?_
      rw [← hG0]
      exact (normalize_eq_iff hG.2.1).2 ⟨-v, by
        rw [hv, SkewGluing.translate_translate]; simp [cornerL, SkewGluing.translate]⟩
    · refine Or.inr ?_
      rw [← hG0]
      exact (normalize_eq_iff hG.2.1).2 ⟨(-1, -1) - v, by
        rw [hrot, hv, SkewGluing.translate_translate]; simp⟩
  · rintro (rfl | rfl)
    · exact mem _ isConnectedSkew_cornerL rfl
    · exact mem _ (isConnectedSkew_rotate isConnectedSkew_cornerL) (cellSchur_rotate _)

/-- `ex:two-corners`: `(2, 1)` has a class of two diagrams. -/
theorem ncard_cornerL : (normalizedSchurClass cornerL).ncard = 2 := by
  rw [normalizedSchurClass_cornerL]
  refine Set.ncard_pair fun h => ?_
  have h1 : normalize (cornerL) ≠ normalize (rotate cornerL) := by
    unfold cornerL
    decide +kernel
  exact h1 h

/-- **`ex:two-corners`**: the class of `(2, 1) ∘_∅ (2, 1)` has exactly four members. -/
theorem ncard_corners :
    (normalizedSchurClass (cornerMark.compose cornerL)).ncard = 4 := by
  have h := ncard_product_marks isIrreducibleFactorization_corners
  have hm : markCount [cornerMark] = 1 := by
    simp [markCount, show ¬ IsSelfTurned cornerMark.E from not_isSelfTurned_cornerL]
  rw [hm, ncard_cornerL] at h
  exact h

/-- `ex:two-corners`: the class of `(2, 1) ∘_∅ (2, 1)` is the set of the four composites. -/
theorem normalizedSchurClass_corners :
    normalizedSchurClass (cornerMark.compose cornerL) =
      {normalize (cornerMark.compose cornerL), normalize (cornerMark.rotate.compose cornerL),
        normalize (cornerMark.compose (rotate cornerL)),
        normalize (cornerMark.rotate.compose (rotate cornerL))} := by
  classical
  set L := [normalize (cornerMark.compose cornerL), normalize (cornerMark.rotate.compose cornerL),
    normalize (cornerMark.compose (rotate cornerL)),
    normalize (cornerMark.rotate.compose (rotate cornerL))] with hL
  have hcard : L.toFinset.card = 4 := by
    exact (List.toFinset_card_of_nodup corners_distinct).trans rfl
  have hfin : (normalizedSchurClass (cornerMark.compose cornerL)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [ncard_corners]; decide)
  have hsub : (L.toFinset : Set Diagram) ⊆ normalizedSchurClass (cornerMark.compose cornerL) := by
    intro G hG
    have key : ∀ D, (D = cornerL ∨ D = rotate cornerL) →
        ∀ ω : MarkedInner, (ω = cornerMark ∨ ω = cornerMark.rotate) →
        IsConnectedSkew (ω.compose D) →
        normalize (ω.compose D) ∈ normalizedSchurClass (cornerMark.compose cornerL) := by
      intro D hD ω hω hc
      have hn : normalize (ω.compose D) = translate (-(sw (ω.compose D))) (ω.compose D) := rfl
      refine ⟨by rw [hn]; exact isConnectedSkew_translate _ hc, ?_, sw_normalize hc.2.1⟩
      change cellSchur (translate (-(sw (ω.compose D))) (ω.compose D)) = _
      rw [cellSchur_translate]
      exact corners_cellSchur D hD ω hω
    have conn : ∀ D ∈ [cornerMark.compose cornerL, cornerMark.rotate.compose cornerL,
        cornerMark.compose (rotate cornerL), cornerMark.rotate.compose (rotate cornerL)],
        IsConnectedSkew D := by
      decide +kernel
    rw [Finset.mem_coe, List.mem_toFinset, hL] at hG
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with rfl | rfl | rfl | rfl
    · exact key _ (Or.inl rfl) _ (Or.inl rfl) (conn _ (by simp))
    · exact key _ (Or.inl rfl) _ (Or.inr rfl) (conn _ (by simp))
    · exact key _ (Or.inr rfl) _ (Or.inl rfl) (conn _ (by simp))
    · exact key _ (Or.inr rfl) _ (Or.inr rfl) (conn _ (by simp))
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [ncard_corners, Set.ncard_coe_finset, hcard]) hfin
  rw [← heq, hL]
  simp

end SkewExistenceAyb.SmallRes
