/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Criterion
import SkewParityWord.Example.Residuals
import SkewParityWord.Schur.Independence

/-!
# The parity-word criterion for skew Schur functions

Formalizes `shields-2026-skew-parity-word.tex`, «Introduction» (`sec:intro`), `thm:parity`, with
`s_{X,Y} = s_{X',Y'}` read as equality of skew Schur functions in the ring of symmetric functions.
`SkewParityWord.Criterion` states the theorem in `Lam = ℚ[h₁, h₂, …]`; since the complete
homogeneous functions are algebraically independent (`alphabetEval_X_injOn`), equality in `Lam` is
equality of the skew Schur polynomials of the outer and inner partitions in every number of
variables (`s_eq_iff_schurEq`).  The statements here carry that equality, `SchurEq`, in place of
`F.s = F'.s`: `schurEq_iff_C_eq` is the first clause of `thm:parity` and
`schurEq_criterion_connected` is the clause for unpadded connected diagrams.

Sorry-free.
-/

namespace SkewParityWord

variable {N r N' r' : ℕ}

/-- `thm:parity`, first clause, for skew Schur functions: in a common frame with the same native
row count, the skew Schur functions agree exactly when every parity-word count agrees. -/
theorem schurEq_iff_C_eq (F F' : FlagPair N r) : SchurEq F F' ↔ ∀ w, F.C w = F'.C w :=
  (s_eq_iff_schurEq F F').symm.trans (parity_criterion F F')

/-- `thm:parity`, second clause, for skew Schur functions: for connected unpadded diagrams the
equivalence holds without common parameters, and either equality forces the spans and the row
counts to agree. -/
theorem schurEq_criterion_connected (F : FlagPair N r) (F' : FlagPair N' r')
    (hF : F.UnpaddedConnected) (hF' : F'.UnpaddedConnected) :
    (SchurEq F F' ↔ ∀ w, F.C w = F'.C w) ∧
      ((SchurEq F F' ∨ ∀ w, F.C w = F'.C w) → N = N' ∧ r = r') := by
  have h := parity_criterion_connected F F' hF hF'
  rw [s_eq_iff_schurEq] at h
  exact h

/-- The eight-cell example: the two flag pairs `cellF` and `cellZ` have equal skew Schur
polynomials in every number of variables, hence equal parity-word counts.

**No consumer here:** a non-vacuity witness for `schurEq_iff_C_eq`. -/
theorem cellF_cellZ_schurEq_and_C :
    SchurEq Example.cellF Example.cellZ ∧ ∀ w, Example.cellF.C w = Example.cellZ.C w :=
  have h : SchurEq Example.cellF Example.cellZ :=
    (s_eq_iff_schurEq _ _).mp Example.cellF_s_eq_cellZ_s
  ⟨h, (schurEq_iff_C_eq _ _).mp h⟩

end SkewParityWord
