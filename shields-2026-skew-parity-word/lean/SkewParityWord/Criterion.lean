/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Intervals
import SkewParityWord.Degree
import SkewParityWord.Compound.Forward
import SkewParityWord.Compound.Converse

/-!
# The parity-word criterion

Formalizes `shields-2026-skew-parity-word.tex`, «Introduction» (`sec:intro`), `thm:parity`, and
its proof in «Equality of the word counts and the determinant» (`sec:equivalence`).

The first clause is the conjunction of `parity_forward` (equal determinants give equal word
counts: `eq:minor` for products of shears, then the chronological coefficient) and
`parity_converse` (equal word counts give equal determinants: the generic point
`exp (Σ h_j D_{z^j E₂₁}) exp (D_e) v_G`, then positivity on an alphabet of ones), both in
`SkewParityWord.Compound`.  The second clause reads the span and the row count off the largest
initial run of `O` and the bidegree `eq:bidegree`.

Sorry-free.
-/

namespace SkewParityWord

variable {N r N' r' : ℕ}

/-- `thm:parity`, first clause: in a common frame with the same native row count, equality of
the skew determinants is equality of every parity-word count. -/
theorem parity_criterion (F F' : FlagPair N r) : F.s = F'.s ↔ ∀ w, F.C w = F'.C w :=
  ⟨parity_forward F F', parity_converse F F'⟩

/-- Equal parity-word characters of two unpadded connected diagrams force equal spans and equal
row counts: the largest initial run of `O` in a supported word is `N + 1`, and the bidegree
gives `r`. -/
theorem eq_of_C_eq_connected (F : FlagPair N r) (F' : FlagPair N' r')
    (hF : F.UnpaddedConnected) (hF' : F'.UnpaddedConnected) (h : ∀ w, F.C w = F'.C w) :
    N = N' ∧ r = r' := by
  obtain ⟨⟨w₁, hw₁⟩, hmax⟩ := F.initial_O_max hF
  obtain ⟨⟨w₂, hw₂⟩, hmax'⟩ := F'.initial_O_max hF'
  have hle : N + 1 ≤ N' + 1 := by
    refine hmax' (List.replicate (N + 1) Letter.O ++ w₁) ?_ (N + 1) ?_
    · rw [← h]; exact hw₁
    · simp
  have hle' : N' + 1 ≤ N + 1 := by
    refine hmax (List.replicate (N' + 1) Letter.O ++ w₂) ?_ (N' + 1) ?_
    · rw [h]; exact hw₂
    · simp
  have hN : N = N' := by omega
  subst hN
  refine ⟨rfl, ?_⟩
  have hF1 := (F.bidegree _ hw₁).2
  have hF2 := (F'.bidegree _ (by rw [← h]; exact hw₁)).2
  omega

/-- `thm:parity`, second clause: for nonempty connected diagrams in their unpadded frames the
same equivalence holds without common parameters, and either equality forces the spans and the
row counts to agree. -/
theorem parity_criterion_connected (F : FlagPair N r) (F' : FlagPair N' r')
    (hF : F.UnpaddedConnected) (hF' : F'.UnpaddedConnected) :
    (F.s = F'.s ↔ ∀ w, F.C w = F'.C w) ∧
      ((F.s = F'.s ∨ ∀ w, F.C w = F'.C w) → N = N' ∧ r = r') := by
  have hdim : (F.s = F'.s ∨ ∀ w, F.C w = F'.C w) → N = N' ∧ r = r' := by
    rintro (h | h)
    · exact F.eq_of_s_eq_connected F' hF hF' h
    · exact eq_of_C_eq_connected F F' hF hF' h
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, hdim⟩
  · obtain ⟨rfl, rfl⟩ := hdim (Or.inl h)
    exact parity_forward F F' h
  · obtain ⟨rfl, rfl⟩ := hdim (Or.inr h)
    exact parity_converse F F' h

end SkewParityWord
