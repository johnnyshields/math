-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveHeightInner.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveHeightInner.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveHeightInner.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveContactNonzero

/-!
# The contact cofactors from the square system of the inner

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`).

The lower native coframe is built from a square native system.  The source `E` need not carry one:
the list data of a chart does not force `|Y_E ∩ [0, q)| = |X_E ∩ (0, q)| + 1`
(`scripts/check_height_source.py`).  What the construction needs is a square inner `U` whose
first window sits inside `E` as an inclusion, with the phase `τ` a column and not a row of `U`.
Then the coframe of `U` has `PositiveNative` data against the lists of `E`: the support of `g`
lies on `Y_U ∩ [0, q) ⊆ Y_E`, and the rows of `E` in `(0, q)` are among those of `U`.

**Differs from the paper's route.**  The paper reads the coframe off the literal composite; here
the square system of `U` and the two inclusions are the stated inputs.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing MvPolynomial Finset

variable {E U : Diagram} {q τ : ℕ}

/-- **Contact cofactors against a square inner.**  If the native system of `U` is square, the
first window of `E` against `U` is an inclusion on both lists, and `τ ∈ (0, q)` is a column and
not a row of `U`, then outside a nonzero polynomial `D` of the labels the lower native coframe
exists with `PositiveNative` data against the lists of `E`. -/
theorem positive_contact_nonzero_of_inner (hsq : NativeSquare U q) (hτ0 : 0 < τ) (hτq : τ < q)
    (hτY : (τ : ℤ) ∈ betaY U) (hτX : (τ : ℤ) ∉ betaX U)
    (hX : ∀ x ∈ betaX E, 0 < x → x < q → x ∈ betaX U)
    (hY : ∀ y ∈ betaY U, y < q → y ∈ betaY E) :
    ∃ D : Lambda, D ≠ 0 ∧ ∀ (K : Type) (_ : Field K) (_ : CharZero K) (φ₀ : Lambda →+* K),
      φ₀ D ≠ 0 → ∃ g : K⟦X⟧,
        PositiveNative q τ (betaX E) (betaY E) g (sectionLow q (rawSeries φ₀) g) := by
  obtain ⟨D, hD, h⟩ := positive_contact_nonzero_profile (P := (cellProfile U).2) hsq hτ0 hτq hτY hτX
  refine ⟨D, hD, fun K _ _ φ₀ hφ => ?_⟩
  obtain ⟨g, hg⟩ := h K ‹_› ‹_› φ₀ hφ
  refine ⟨g, hg.g1, hg.l1, hg.gdeg, hg.ldeg, fun k hk hne => ?_, fun x hx h0 hlt => ?_, hg.gtau,
    hg.ltau⟩
  · have hkq : k < q := by
      by_contra hc
      exact hne (hg.gdeg k (not_lt.1 hc))
    exact hY k (hg.gsupp k hk hne) (by exact_mod_cast hkq)
  · exact hg.lrows x (hX x hx h0 hlt) h0 hlt

end SkewRibbonPeriod
